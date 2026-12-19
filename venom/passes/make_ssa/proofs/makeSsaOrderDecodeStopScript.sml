Theory makeSsaOrderDecodeStop
Ancestors
  makeSsaOrderDecodeWindow makeSsaOrderFrame makeSsaOrderCuts makeSsaOrder
  makeSsaOrderCtx ptrDiscipline decodeAbortDefs decodeAbortProps decodeStopReach
  concretizeDecodeRun dftDecodePairedRead contextCodegenRel unitShapeDefs
  venomExecProofs venomInst venomWf venomState stateFrame
  finite_map list rich_list pred_set
  dftGasToListReachBoundary[qualified] makeSsaOrderBasic[qualified] dftWf[qualified]
  fmpStepContract[qualified] o1PassContract[qualified] readWindowTransport[qualified]
  sorting[qualified] words[qualified] o1FrameLockstep

Overload order_decode_ready[local] =
  ``\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
        pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
        i.inst_opcode = NOP``

Overload order_decode_live[local] =
  ``\ps v. !p. MEM p ps ==> ~MEM v p.inst_outputs``

Theorem order_decode_ready_kept[local]:
  order_decode_ready i ==> ~is_pseudo i.inst_opcode /\ ~is_param_opcode i.inst_opcode
Proof
  disch_tac >>
  `pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]` by
    (fs[MEM] >> metis_tac[]) >>
  fs[MEM] >> metis_tac[REWRITE_RULE [MEM] read_window_opcode_facts,
                       fmpStepContractTheory.is_pseudo_param_or_phi]
QED

Theorem order_decode_labels[local]:
  fn_labels (ordered_fn fn) = fn_labels fn
Proof
  simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, make_ssa_order_block_label, MAP_ID]
QED

Theorem order_decode_block_lookup[local]:
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  lookup_block lbl (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb)
Proof
  simp[passSimulationPropsTheory.lookup_block_map, make_ssa_order_block_label]
QED

Theorem order_decode_tail_filters[local]:
  make_ssa_order_tail xs (i::ys) ps /\ ~is_param_opcode i.inst_opcode ==>
  order_params xs = ps /\ order_body xs = i::ys
Proof
  rw[make_ssa_order_tail_def] >> Cases_on `params` >> gvs[] >>
  rename1 `~is_param_opcode p.inst_opcode` >>
  `MEM p (order_params xs)` by metis_tac[MEM_APPEND, MEM] >>
  fs[MEM_FILTER]
QED

Theorem order_decode_location[local]:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  ~is_param_opcode i.inst_opcode ==>
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks =
         SOME (make_ssa_order_block bb) /\
       MEM bb fn.fn_blocks /\ bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
       get_instruction bb s.vs_inst_idx = SOME i /\
       get_instruction (make_ssa_order_block bb) t.vs_inst_idx = SOME i /\
       order_params (DROP s.vs_inst_idx bb.bb_instructions) = ps /\
       order_body (DROP s.vs_inst_idx bb.bb_instructions) =
         DROP t.vs_inst_idx (make_ssa_order_block bb).bb_instructions
Proof
  strip_tac >>
  drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks =
     SOME (make_ssa_order_block bb)` by metis_tac[order_decode_block_lookup] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `ALL_DISTINCT bb.bb_instructions` by
    metis_tac[dftWfTheory.wf_fn_block_inst_ids_distinct, ALL_DISTINCT_MAP] >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
   get_instruction (make_ssa_order_block bb) t.vs_inst_idx = SOME i` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, order_decode_labels,
              optionTheory.SOME_11] >>
  `make_ssa_order_tail (DROP s.vs_inst_idx bb.bb_instructions)
     (DROP t.vs_inst_idx (make_ssa_order_block bb).bb_instructions) ps` by
    fs[make_ssa_order_cut_def] >>
  qexists_tac `bb` >> simp[] >> metis_tac[order_decode_tail_filters]
QED

Theorem order_decode_prefix_live[local]:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pre ++ (prefix ++ tail) /\
  EVERY order_decode_ready prefix /\ ps = order_params (prefix ++ tail) /\
  MEM j prefix /\ MEM (Var v) j.inst_operands ==>
  order_decode_live ps v
Proof
  strip_tac >> rpt strip_tac >>
  `~is_pseudo j.inst_opcode` by (fs[EVERY_MEM] >> metis_tac[REWRITE_RULE [MEM] order_decode_ready_kept]) >>
  `EVERY (\j. ~is_param_opcode j.inst_opcode) prefix` by
    (fs[EVERY_MEM] >> metis_tac[REWRITE_RULE [MEM] order_decode_ready_kept]) >>
  `order_params prefix = []` by fs[FILTER_EQ_NIL, EVERY_MEM] >>
  `MEM p tail /\ is_param_opcode p.inst_opcode` by
    gvs[FILTER_APPEND_DISTRIB, MEM_FILTER] >>
  qpat_x_assum `MEM j prefix` (strip_assume_tac o REWRITE_RULE [Once MEM_SPLIT]) >>
  rename1 `prefix = l ++ j::r` >>
  `bb.bb_instructions = (pre ++ l) ++ j::(r ++ tail)` by
    (qpat_assum `bb.bb_instructions = _` SUBST1_TAC >> simp[APPEND_ASSOC]) >>
  metis_tac[make_ssa_order_pending_disjoint, MEM_APPEND]
QED

Theorem order_decode_prefix[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  DROP k bb.bb_instructions = prefix ++ tail /\ EVERY order_decode_ready prefix /\
  order_params (DROP k bb.bb_instructions) = ps ==>
  order_body (DROP k bb.bb_instructions) = prefix ++ order_body tail /\
  EVERY inst_wf prefix /\
  (!j v. MEM j prefix /\ MEM (Var v) j.inst_operands ==> order_decode_live ps v)
Proof
  strip_tac >>
  `EVERY (\j. ~is_param_opcode j.inst_opcode) prefix` by
    (fs[EVERY_MEM] >> metis_tac[REWRITE_RULE [MEM] order_decode_ready_kept]) >>
  `bb.bb_instructions = TAKE k bb.bb_instructions ++ (prefix ++ tail)` by
    metis_tac[TAKE_DROP] >>
  conj_tac >- simp[FILTER_APPEND_DISTRIB, FILTER_EQ_ID] >>
  conj_tac >- (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[MEM_APPEND]) >>
  rpt gen_tac >> strip_tac >>
  `ps = order_params (prefix ++ tail)` by metis_tac[] >>
  metis_tac[order_decode_prefix_live]
QED

Overload order_decode_agree[local] =
  ``\live (u:venom_state) (q:venom_state).
    u.vs_memory = q.vs_memory /\ u.vs_labels = q.vs_labels /\
    !v. live v ==> lookup_var v u = lookup_var v q``

Theorem order_decode_eval[local]:
  order_decode_agree live u q /\ MEM opnd i.inst_operands /\
  (!v. MEM (Var v) i.inst_operands ==> live v) ==>
  eval_operand opnd u = eval_operand opnd q
Proof
  Cases_on `opnd` >> simp[eval_operand_def] >> metis_tac[]
QED

Theorem order_decode_agree_update[local]:
  order_decode_agree live u q ==>
  order_decode_agree live (update_var out w u) (update_var out w q)
Proof
  rw[update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Theorem order_decode_agree_idx[local]:
  order_decode_agree live (u with vs_inst_idx := n) (q with vs_inst_idx := m) <=>
  order_decode_agree live u q
Proof
  simp[lookup_var_def]
QED

Theorem order_decode_step[local]:
  order_decode_agree live u q /\
  (!v. MEM (Var v) i.inst_operands ==> live v) /\
  inst_wf i /\ order_decode_ready i /\ step_inst_base i u = OK u' ==>
  ?q'. step_inst_base i q = OK q' /\ order_decode_agree live u' q'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!opnd. MEM opnd i.inst_operands ==> eval_operand opnd u = eval_operand opnd q` by
    metis_tac[order_decode_eval] >>
  `LIST_REL (\op op'. !x. eval_operand op u = SOME x ==> eval_operand op' q = SOME x)
     i.inst_operands i.inst_operands` by
    (simp[LIST_REL_EL_EQN] >> metis_tac[EL_MEM]) >>
  mp_tac (Q.INST [`i'` |-> `i`, `rename` |-> `I`, `t` |-> `q`, `u1` |-> `u'`]
    readWindowTransportTheory.decode_step_operand_values) >>
  (impl_tac >- (fs[MAP_ID, MEM] >> metis_tac[])) >>
  strip_tac >- metis_tac[] >> metis_tac[order_decode_agree_update, combinTheory.I_THM]
QED

Theorem order_decode_replay[local]:
  !prefix u q. EVERY inst_wf prefix /\
    (!j v. MEM j prefix /\ MEM (Var v) j.inst_operands ==> live v) /\
    order_decode_agree live u q /\ pure_decode_run prefix u ==>
    pure_decode_run prefix q
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_wf h /\ EVERY inst_wf prefix` by fs[] >>
  `!v. MEM (Var v) h.inst_operands ==> live v` by metis_tac[MEM] >>
  qpat_x_assum `pure_decode_run (_::_) u`
    (DISJ_CASES_TAC o PURE_REWRITE_RULE [Once pure_decode_run_def])
  >- (`decode_fault_at h q` by (fs[decode_fault_at_def] >> metis_tac[order_decode_eval, MEM]) >>
      rw[Once pure_decode_run_def]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac (qx_choose_then `s'` strip_assume_tac)) >>
  `?q'. step_inst_base h q = OK q' /\ order_decode_agree live s' q'` by
    (irule order_decode_step >> simp[] >> conj_tac
     >- (qexists_tac `u` >> simp[]) >>
     metis_tac[]) >>
  `pure_decode_run prefix (q' with vs_inst_idx := SUC q.vs_inst_idx)` by
    (first_x_assum irule >> simp[] >> conj_tac >- metis_tac[MEM] >>
     qexists_tac `s' with vs_inst_idx := SUC u.vs_inst_idx` >> fs[lookup_var_def]) >>
  simp[Once pure_decode_run_def] >> metis_tac[]
QED
Theorem order_decode_inst_mem[local]:
  MEM i (fn_insts (ordered_fn fn)) <=> MEM i (fn_insts fn)
Proof
  simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM, MEM_MAP, PULL_EXISTS] >>
  metis_tac[sortingTheory.PERM_MEM_EQ, makeSsaOrderBasicTheory.make_ssa_order_block_insts_perm]
QED

Theorem order_decode_retpc[local]:
  retpc_var (ordered_fn fn) v <=> retpc_var fn v
Proof
  metis_tac[retpc_var_def, copy_phi_var_mono, order_decode_inst_mem]
QED

Theorem order_decode_pending_var[local]:
  !ps s G tv.
    make_ssa_params_ready ps s /\ order_decode_live ps x ==>
    lookup_var x (make_ssa_param_updates (make_ssa_param_reads ps s) s) = lookup_var x s /\
    FLOOKUP (make_ssa_param_provenance ps PG G) x = FLOOKUP G x /\
    FLOOKUP (FOLDL (\m p. m |+ (HD p.inst_outputs,{}:num set)) tv ps) x = FLOOKUP tv x
Proof
  Induct >> simp[] >> rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  drule_all make_ssa_order_param_shape >> strip_tac >>
  rename1 `p.inst_outputs = [out]` >>
  `x <> out` by
    (qpat_x_assum `!p'. _ ==> ~MEM x p'.inst_outputs` (qspec_then `p` mp_tac) >>
     simp[MEM] >> metis_tac[]) >>
  qabbrev_tac `w = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  qabbrev_tac `u = update_var out w s` >>
  `make_ssa_param_reads ps u = make_ssa_param_reads ps s` by
    (Induct_on `ps` >> simp[Abbr `u`, update_var_def]) >>
  qpat_x_assum `!s G tv. _` (qspecl_then
    [`u`, `step_prov PG G p ARB`, `tv |+ (out,{})`] mp_tac) >>
  (impl_tac >- (fs[make_ssa_params_ready_def, Abbr `u`, update_var_def] >> metis_tac[])) >>
  simp[GSYM (Abbr `w`), GSYM (Abbr `u`)] >>
  drule_all make_ssa_order_param_ghost >> strip_tac >>
  strip_tac >> fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE, FLOOKUP_set_prov]
QED

Theorem order_decode_cut_live[local]:
  make_ssa_order_cut fn s t ps /\ order_decode_live ps x ==>
  lookup_var x t = lookup_var x s /\
  FLOOKUP (make_ssa_param_provenance ps PG G) x = FLOOKUP G x /\
  op_taint (make_ssa_param_taint ps tn) (Var x) = op_taint tn (Var x)
Proof
  strip_tac >>
  `make_ssa_params_ready ps s /\ t =
    make_ssa_param_updates (make_ssa_param_reads ps s) s with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def] >>
  qspecl_then [`ps`, `s`, `G`, `tn.t_var`] mp_tac order_decode_pending_var >>
  (impl_tac >- simp[]) >>
  qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx` (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[lookup_var_def, op_taint_def, var_taint_def]
QED

(* Separate admissibility of the relocation from admissibility of its test state. *)
Overload order_decode_move[local] =
  ``\G r.
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
       (r v = b \/ r v + z < dimword (:256)) /\
       (b + z < 2 ** 254 ==> r v + z < 2 ** 254)) /\
    (!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
       0 < z ==> r u = r v)``

Overload order_decode_fields[local] =
  ``\(q:venom_state) (s:venom_state).
    q.vs_labels = s.vs_labels /\ q.vs_call_ctx = s.vs_call_ctx /\
    q.vs_returndata = s.vs_returndata /\ q.vs_code = s.vs_code /\
    q.vs_data_section = s.vs_data_section``

Overload order_decode_test[local] =
  ``\G tn fn s r q.
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
      lookup_var v q = OPTION_MAP (reloc_var_val G r v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v q)) /\
    order_decode_fields q s``

Theorem order_decode_fields_cut[local]:
  make_ssa_order_cut fn s t ps ==> order_decode_fields t s
Proof
  disch_then (mp_tac o MATCH_MP make_ssa_order_cut_control) >>
  simp[execution_frame_def, venom_state_component_equality]
QED

Theorem order_decode_extend[local]:
  order_decode_move G' r /\ (!v. live v ==> FLOOKUP G' v = FLOOKUP G v) ==>
  ?rS. order_decode_move G rS /\
       (!v. live v ==> reloc_var_val G rS v = reloc_var_val G' r v)
Proof
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `r`] decode_reloc_extend_live) >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  qexists_tac `reloc` >> simp[] >> rpt strip_tac >>
  rename1 `live v` >> `FLOOKUP G' v = FLOOKUP G v` by metis_tac[] >>
  Cases_on `FLOOKUP G v` >- simp[reloc_var_val_def, FUN_EQ_THM] >>
  PairCases_on `x` >> `reloc v = r v` by metis_tac[] >>
  simp[reloc_var_val_def, FUN_EQ_THM]
QED

Theorem order_decode_test_values[local]:
  order_decode_test G' tn' fn' t r q /\ order_decode_fields t s /\
  (!v. live v ==> lookup_var v t = lookup_var v s /\
     op_taint tn' (Var v) = op_taint tn (Var v) /\
     (retpc_var fn' v <=> retpc_var fn v) /\
     reloc_var_val G rS v = reloc_var_val G' r v) ==>
  ?u. order_decode_test G tn fn s rS u /\ order_decode_agree live u q
Proof
  strip_tac >>
  qabbrev_tac `value = \v. if live v then lookup_var v q else
    OPTION_MAP (reloc_var_val G rS v) (lookup_var v s)` >>
  `FINITE {v | IS_SOME (value v)}` by
    (irule SUBSET_FINITE >> qexists_tac `FDOM q.vs_vars UNION FDOM s.vs_vars` >>
     simp[SUBSET_DEF, Abbr `value`, lookup_var_def] >> gen_tac >>
     Cases_on `live x` >> simp[FLOOKUP_DEF] >>
     Cases_on `x IN FDOM q.vs_vars` >> Cases_on `x IN FDOM s.vs_vars` >> simp[]) >>
  qabbrev_tac `u = q with vs_vars := FUN_FMAP (\v. THE (value v)) {v | IS_SOME (value v)}` >>
  `!v. lookup_var v u = value v` by
    (simp[Abbr `u`, lookup_var_def, FLOOKUP_FUN_FMAP] >>
     gen_tac >> Cases_on `value v` >> simp[]) >>
  qexists_tac `u` >> simp[] >> rpt conj_tac
  >- (simp[Abbr `value`] >> metis_tac[])
  >- (simp[Abbr `value`] >> rpt strip_tac >> Cases_on `live v` >- (simp[] >> metis_tac[]) >>
      Cases_on `lookup_var v s` >> fs[]) >>
  fs[Abbr `u`, Abbr `value`]
QED

Theorem order_decode_source_test[local]:
  make_ssa_order_cut fn s t ps /\
  order_decode_move (make_ssa_param_provenance ps PG G) r /\
  order_decode_test (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn)
    (ordered_fn fn) t r q ==>
  ?rS u. order_decode_move G rS /\ order_decode_test G tn fn s rS u /\
         order_decode_agree (order_decode_live ps) u q
Proof
  strip_tac >>
  qabbrev_tac `live = order_decode_live ps` >>
  `!v. live v ==>
    lookup_var v t = lookup_var v s /\
    FLOOKUP (make_ssa_param_provenance ps PG G) v = FLOOKUP G v /\
    op_taint (make_ssa_param_taint ps tn) (Var v) = op_taint tn (Var v)` by
    (simp[Abbr `live`] >> metis_tac[order_decode_cut_live]) >>
  `?rS. order_decode_move G rS /\
    (!v. live v ==>
      reloc_var_val G rS v = reloc_var_val (make_ssa_param_provenance ps PG G) r v)` by
    (irule order_decode_extend >> metis_tac[]) >>
  `?u. order_decode_test G tn fn s rS u /\ order_decode_agree live u q` by
    (irule order_decode_test_values >>
     qexistsl_tac [`make_ssa_param_provenance ps PG G`, `ordered_fn fn`, `r`, `t`,
                   `make_ssa_param_taint ps tn`] >>
     metis_tac[order_decode_fields_cut, order_decode_retpc]) >>
  qexistsl_tac [`rS`, `u`] >> simp[Abbr `live`] >> metis_tac[]
QED

(* Only decode-ready prefixes are preserved, not the whole source suffix. *)
Overload order_decode_prefixes[local] =
  ``\live xs ys. !prefix tail. xs = prefix ++ tail /\ EVERY order_decode_ready prefix ==>
    (?rest. ys = prefix ++ rest) /\ EVERY inst_wf prefix /\
    (!j v. MEM j prefix /\ MEM (Var v) j.inst_operands ==> live v)``

Theorem order_decode_prefixes_cut[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  order_params (DROP k bb.bb_instructions) = ps /\
  order_body (DROP k bb.bb_instructions) = ys ==>
  order_decode_prefixes (order_decode_live ps) (DROP k bb.bb_instructions) ys
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all order_decode_prefix >> strip_tac >> metis_tac[]
QED

Theorem order_decode_pure_arm[local]:
  order_decode_prefixes live xs ys /\ order_decode_agree live u q /\
  pure_decode_run xs u ==> pure_decode_run ys q
Proof
  strip_tac >> drule pure_decode_run_unchanged_prefix >> strip_tac >>
  qpat_x_assum `!prefix tail. _` drule_all >> strip_tac >>
  `pure_decode_run prefix q` by metis_tac[order_decode_replay] >>
  metis_tac[pure_decode_run_append]
QED

Theorem order_decode_read_prefix[local]:
  get_instruction bb k = SOME i /\ read_window_anchored bb.bb_instructions k m ==>
  ?tail. DROP k bb.bb_instructions =
    (i::TAKE (m-k) (DROP (SUC k) bb.bb_instructions)) ++ tail /\
    EVERY order_decode_ready (i::TAKE (m-k) (DROP (SUC k) bb.bb_instructions))
Proof
  strip_tac >> `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by
    fs[get_instruction_def] >>
  qexists_tac `DROP (m-k) (DROP (SUC k) bb.bb_instructions)` >>
  conj_tac
  >- (drule DROP_EL_CONS >> simp[arithmeticTheory.ADD1]) >>
  drule anchored_window_opcodes >>
  simp[EVERY_MEM] >> fs[read_window_anchored_def, MEM] >> metis_tac[]
QED

Overload order_decode_read_run[local] =
  ``\bb k i (u:venom_state).
    ?m u' out. read_window_anchored bb.bb_instructions k m /\
      step_inst_base i u = OK u' /\ i.inst_outputs = [out] /\
      !v. pure_decode_run (TAKE (m-k) (DROP (SUC k) bb.bb_instructions))
        (update_var out v u' with vs_inst_idx := SUC u.vs_inst_idx)``

Theorem order_decode_read_arm[local]:
  bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
  get_instruction bb k = SOME i /\ get_instruction (make_ssa_order_block bb) k' = SOME i /\
  order_decode_prefixes live (DROP k bb.bb_instructions)
    (DROP k' (make_ssa_order_block bb).bb_instructions) /\
  order_decode_agree live u q /\ order_decode_read_run bb k i u ==>
  order_decode_read_run (make_ssa_order_block bb) k' i q
Proof
  strip_tac >>
  `?tail. DROP k bb.bb_instructions = (i::TAKE (m-k) (DROP (SUC k) bb.bb_instructions)) ++ tail /\
    EVERY order_decode_ready (i::TAKE (m-k) (DROP (SUC k) bb.bb_instructions))` by
    metis_tac[order_decode_read_prefix] >>
  drule_all make_ssa_order_kept_decode_window >> strip_tac >>
  qabbrev_tac `win = TAKE (m-k) (DROP (SUC k) bb.bb_instructions)` >>
  qpat_x_assum `!prefix tail. _` (qspecl_then [`i::win`, `tail`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `inst_wf i /\ EVERY inst_wf win` by fs[] >>
  `!v. MEM (Var v) i.inst_operands ==> live v` by metis_tac[MEM] >>
  `?q'. step_inst_base i q = OK q' /\ order_decode_agree live u' q'` by
    (irule order_decode_step >> fs[] >> qexists_tac `u` >> simp[]) >>
  qexistsl_tac [`m'`, `q'`, `out`] >> simp[] >> gen_tac >>
  `order_decode_agree live (update_var out v u' with vs_inst_idx := SUC u.vs_inst_idx)
     (update_var out v q' with vs_inst_idx := SUC q.vs_inst_idx)` by
    (PURE_REWRITE_TAC [order_decode_agree_idx] >> metis_tac[order_decode_agree_update]) >>
  metis_tac[order_decode_replay, MEM]
QED

Overload order_decode_outcome[local] =
  ``\bb k u. if k < LENGTH bb.bb_instructions /\
                MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
    then order_decode_read_run bb k (EL k bb.bb_instructions) u
    else pure_decode_run (DROP k bb.bb_instructions) u``

Theorem order_decode_outcome_cut[local]:
  bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
  get_instruction bb k = SOME i /\ get_instruction (make_ssa_order_block bb) k' = SOME i /\
  order_decode_prefixes live (DROP k bb.bb_instructions)
    (DROP k' (make_ssa_order_block bb).bb_instructions) /\
  order_decode_agree live u q /\ order_decode_outcome bb k u ==>
  order_decode_outcome (make_ssa_order_block bb) k' q
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
   k' < LENGTH (make_ssa_order_block bb).bb_instructions /\
   EL k' (make_ssa_order_block bb).bb_instructions = i` by fs[get_instruction_def] >>
  qpat_x_assum `order_decode_outcome bb k u` mp_tac >>
  Cases_on `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` >>
  asm_rewrite_tac[] >> disch_tac
  >- (irule order_decode_read_arm >> metis_tac[]) >>
  irule order_decode_pure_arm >> metis_tac[]
QED

Theorem order_decode_reloc_at[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  (decode_prefix_reloc_ok G tn fn s <=>
   !r q. order_decode_move G r /\ order_decode_test G tn fn s r q ==>
         order_decode_outcome bb s.vs_inst_idx q)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [decode_prefix_reloc_ok_def, optionTheory.SOME_11,
                       UNWIND_THM2, UNWIND_THM1, CONJ_ASSOC]
QED

Theorem order_decode_cut_reloc[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  make_ssa_order_cut fn s t ps /\ active_inst fn i s /\
  active_inst (ordered_fn fn) i t /\ ~is_param_opcode i.inst_opcode /\
  decode_prefix_reloc_ok G tn fn s ==>
  decode_prefix_reloc_ok (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn)
    (ordered_fn fn) t
Proof
  strip_tac >> drule_all order_decode_location >> strip_tac >>
  qabbrev_tac `live = order_decode_live ps` >>
  `order_decode_prefixes live (DROP s.vs_inst_idx bb.bb_instructions)
     (DROP t.vs_inst_idx (make_ssa_order_block bb).bb_instructions)` by
    (simp_tac bool_ss [Abbr `live`] >> metis_tac[order_decode_prefixes_cut]) >>
  qpat_x_assum `decode_prefix_reloc_ok G tn fn s` mp_tac >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
    (fn th => REWRITE_TAC [MATCH_MP order_decode_reloc_at th]) >>
  disch_tac >>
  qpat_assum `lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks = SOME _`
    (fn th => REWRITE_TAC [MATCH_MP order_decode_reloc_at th]) >>
  qx_genl_tac [`r`, `q`] >> disch_tac >>
  `?rS u. order_decode_move G rS /\ order_decode_test G tn fn s rS u /\
      order_decode_agree live u q` by
    (simp_tac bool_ss [Abbr `live`] >> mp_tac order_decode_source_test >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> simp_tac bool_ss []) >>
  qpat_x_assum `!r q. _ ==> order_decode_outcome _ _ q`
    (qspecl_then [`rS`, `u`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> disch_tac >>
  irule order_decode_outcome_cut >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`i`, `s.vs_inst_idx`, `live`, `u`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem make_ssa_order_decode_stop:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  make_ssa_order_cut fn s t ps /\ active_inst fn i s /\
  active_inst (ordered_fn fn) i t /\ ~is_param_opcode i.inst_opcode /\
  decode_stop G tn fn s ==>
  decode_stop (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn)
    (ordered_fn fn) t
Proof
  strip_tac >> fs[decode_stop_def] >>
  `decode_prefix_reloc_ok (make_ssa_param_provenance ps PG G)
     (make_ssa_param_taint ps tn) (ordered_fn fn) t` by
    metis_tac[order_decode_cut_reloc] >>
  drule_all order_decode_location >> strip_tac >> simp[] >>
  conj_tac
  >- (simp[in_decode_abort_prefix_def] >> metis_tac[decode_prefix_reloc_ok_abort_prefix]) >>
  rpt strip_tac >> irule MEM_lookup_block >> simp[] >>
  fs[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, make_ssa_order_block_label]
QED
