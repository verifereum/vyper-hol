Theory midRu45Blocks
Ancestors
  midRu45Steps midRu45Padding midRu45Scope o2RunRemoveUnusedKeep
  o2RunAssignElim o2RunKeepBoundary o2Keep2Step o1PassLift o1ContractSue
  o2RemoveUnusedKeepShape o2RemoveUnusedKeepOrder
  ctxLookupAgree removeUnusedProofs removeUnusedDefs removeUnusedCorrectnessProofs dftRunRel contextCodegenRel contextCodegenRelProps
  gasEvents gasEventPadding gasEventsFuel gasCount
  venomExecSemantics venomExecProofs venomExecProps venomInstProps venomWf
  venomInst venomState venomFnInstsProofs stateEquiv stateFrame list rich_list arithmetic

val kept = ``\i. MEM i (fn_insts fn')``;
val del_eq = ``del = (\e. FST e = fn.fn_name /\ ~?j. MEM j (fn_insts fn') /\ j.inst_id = SND e)``;
val pad_tail = ``lift_result (\u v. gas_event_pad (del:string # num -> bool) tail u.vs_gas_readings v.vs_gas_readings)
  (\u v. gas_event_pad del tail u.vs_gas_readings v.vs_gas_readings)
  (\u v. gas_event_pad del tail u.vs_gas_readings v.vs_gas_readings)``;
val ru_pre = ``wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_entry_state fn root /\ MEM fn C.ctx_functions /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  ctx_agree R C D /\ fn_calls_within R fn /\ ~R fn.fn_name /\ ^del_eq``;

Triviality ru45_next_reachable:
  wf_function fn /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  frame_reach C fn root i s /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK u ==>
  ?j. get_instruction bb (SUC s.vs_inst_idx) = SOME j /\
      frame_reach C fn root j (u with vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb
Proof
  strip_tac >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM,wf_function_bb_well_formed] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (fs[get_instruction_def] >> metis_tac[non_terminator_not_last]) >>
  qexists_tac `EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  simp[get_instruction_def] >>
  irule (cj 2 frame_reach_rules) >>
  conj_tac >- (irule lookup_instruction_active >> qexists_tac `bb` >> simp[get_instruction_def]) >>
  qexistsl_tac [`fuel`,`i`] >> simp[]
QED

Triviality drop_head:
  get_instruction bb k = SOME i ==>
  DROP k bb.bb_instructions = i::DROP (SUC k) bb.bb_instructions
Proof
  simp[get_instruction_def,DROP_CONS_EL]
QED

Theorem ru45_block:
  !s t i tail.
    ^ru_pre /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C fn root i s /\
    ctx_labels_bound C s.vs_labels /\
    DROP t.vs_inst_idx bb'.bb_instructions = FILTER ^kept (DROP s.vs_inst_idx bb.bb_instructions) /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad del (gas_events_block fuel C fn.fn_name bb s ++ tail)
      s.vs_gas_readings t.vs_gas_readings ==>
    gas_events_block fuel D fn'.fn_name bb' t =
      FILTER (\e. ~del e) (gas_events_block fuel C fn.fn_name bb s) /\
    keep2_result_rel fn fn' (exec_block fuel C bb s) (exec_block fuel D bb' t) /\
    ^pad_tail (exec_block fuel C bb s) (exec_block fuel D bb' t) /\
    (!u. exec_block fuel C bb s = OK u ==>
      ?j z. frame_reach C fn root j z /\ is_terminator j.inst_opcode /\ step_inst fuel C j z = OK u)
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `v = s.vs_inst_idx` SUBST_ALL_TAC >>
  rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o List.concat o map CONJUNCTS o CONJUNCTS) >>
  `fn'.fn_name = fn.fn_name` by metis_tac[ru_function_fn_name] >>
  `ctx_agree R C C` by metis_tac[ctx_agree_def] >>
  `MEM i (fn_insts fn)` by (fs[get_instruction_def] >> metis_tac[lookup_block_MEM,MEM_fn_insts,EL_MEM]) >>
  `inst_calls_within R i` by fs[fn_calls_within_def,EVERY_MEM] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by metis_tac[drop_head] >>
  `gas_events_block fuel C fn.fn_name bb s =
    gas_events_step fuel C fn.fn_name i s ++
    (case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel C fn.fn_name bb (z with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => [])` by metis_tac[gas_events_block_at] >>
  `exec_block fuel C bb s =
    case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then if z.vs_halted then Halt z else OK z
      else exec_block fuel C bb (z with vs_inst_idx := SUC s.vs_inst_idx)
    | Halt z => Halt z | Abort a z => Abort a z | IntRet ret z => IntRet ret z
    | Error e => Error e` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  Cases_on `MEM i (fn_insts fn')`
  >- suspend "kept"
  >> suspend "deleted"
QED

Resume ru45_block[kept]:
  `DROP t.vs_inst_idx bb'.bb_instructions = i::FILTER ^kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (qpat_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME i` by metis_tac[ru_get_drop] >>
  `DROP (SUC t.vs_inst_idx) bb'.bb_instructions = FILTER ^kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    metis_tac[drop_head,CONS_11] >>
  qabbrev_tac `rest = (case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel C fn.fn_name bb (z with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => []) ++ tail` >>
  `gas_event_pad del (gas_events_step fuel C fn.fn_name i s ++ rest)
    s.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `gas_event_pad del (gas_events_block _ _ _ _ _ ++ _) _ _` mp_tac >>
     qpat_assum `gas_events_block fuel C fn.fn_name bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `rest`,APPEND_ASSOC]) >>
  `EVERY (\e. ~del e) (gas_events_step fuel C fn.fn_name i s)` by
    (irule ru45_kept_events >> fs[] >> metis_tac[]) >>
  `FILTER (\e. ~del e) (gas_events_step fuel C fn.fn_name i s) = gas_events_step fuel C fn.fn_name i s` by
    simp[FILTER_EQ_ID] >>
  `gas_events_step fuel D fn.fn_name i t = gas_events_step fuel C fn.fn_name i s /\
    keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel D i t) /\
    lift_result (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
      (step_inst fuel C i s) (step_inst fuel D i t)` by
    (irule ru45_kept_step >> fs[] >> metis_tac[]) >>
  `exec_block fuel D bb' t =
    case step_inst fuel D i t of OK z =>
      if is_terminator i.inst_opcode then if z.vs_halted then Halt z else OK z
      else exec_block fuel D bb' (z with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt z => Halt z | Abort a z => Abort a z | IntRet ret z => IntRet ret z
    | Error e => Error e` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `gas_events_block fuel D fn'.fn_name bb' t =
    gas_events_step fuel D fn'.fn_name i t ++
    (case step_inst fuel D i t of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel D fn'.fn_name bb' (z with vs_inst_idx := SUC t.vs_inst_idx)
     | _ => [])` by metis_tac[gas_events_block_at] >>
  qpat_assum `exec_block fuel C bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `exec_block fuel D bb' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_block fuel C fn.fn_name bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_block fuel D fn'.fn_name bb' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `del = _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel D i t` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr `rest`,FILTER_APPEND] >>
  fs[] >>
  rename1 `step_inst fuel C i s = OK u` >> rename1 `step_inst fuel D i t = OK v` >>
  `u.vs_halted = v.vs_halted` by fs[keep2_state_lookup,execution_frame_def] >>
  Cases_on `is_terminator i.inst_opcode` >> fs[]
  >- (Cases_on `v.vs_halted` >> fs[keep2_result_rel_def,lift_result_def,keep2_state_lookup] >> metis_tac[]) >>
  suspend "kept_next"
QED

Resume ru45_block[kept_next]:
  drule_all ru45_next_reachable >> strip_tac >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `v1 = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `keep2_state_agrees fn fn' u1 v1` by metis_tac[ru_keep2_idx,markerTheory.Abbrev_def] >>
  `DROP v1.vs_inst_idx bb'.bb_instructions = FILTER ^kept (DROP u1.vs_inst_idx bb.bb_instructions)` by simp[Abbr `u1`,Abbr `v1`] >>
  `gas_event_pad del (gas_events_block fuel C fn.fn_name bb u1 ++ tail) u1.vs_gas_readings v1.vs_gas_readings` by
    simp[Abbr `u1`,Abbr `v1`] >>
  `ctx_labels_bound C u1.vs_labels` by (simp[Abbr `u1`] >> metis_tac[ctx_labels_bound_step]) >>
  qpat_x_assum `!y. _ ==> !s. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (fs[get_instruction_def] >> decide_tac) >>
  disch_then (qspec_then `u1` mp_tac) >>
  impl_tac >- simp[Abbr `u1`] >>
  disch_then (qspecl_then [`v1`,`j`,`tail`] mp_tac) >>
  impl_tac >- (simp[ETA_THM,Abbr `u1`,Abbr `v1`]) >>
  simp[Abbr `u1`,Abbr `v1`]
QED

Resume ru45_block[deleted]:
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    metis_tac[ru45_deleted_total] >>
  `?u. step_inst fuel C i s = OK u` by metis_tac[ru45_deleted_total] >>
  `keep2_state_agrees fn fn' u t` by
    (irule ru_deleted_ok_state >> qexistsl_tac [`C`,`fuel`,`i`,`s`] >>
     simp[] >> metis_tac[ru45_deleted_total,ru_deleted_outputs]) >>
  `FILTER (\e. ~del e) (gas_events_step fuel C fn.fn_name i s) = []` by
    (irule ru45_deleted_events >> fs[] >> metis_tac[]) >>
  drule_all ru45_next_reachable >> strip_tac >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `keep2_state_agrees fn fn' u1 t` by
    (qpat_assum `keep2_state_agrees fn fn' u t`
       (mp_tac o Q.INST [`a` |-> `SUC s.vs_inst_idx`,`b` |-> `t.vs_inst_idx`] o MATCH_MP ru_keep2_idx) >>
     simp[Abbr `u1`,venom_state_component_equality]) >>
  `DROP t.vs_inst_idx bb'.bb_instructions = FILTER ^kept (DROP u1.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[Abbr `u1`]) >>
  `gas_events_block fuel C fn.fn_name bb s = gas_events_step fuel C fn.fn_name i s ++ gas_events_block fuel C fn.fn_name bb u1` by
    simp[Abbr `u1`] >>
  `u1.vs_gas_readings = DROP (LENGTH (gas_events_step fuel C fn.fn_name i s)) s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >>
     simp[gas_count_suffix_def,gas_events_length,Abbr `u1`]) >>
  `gas_event_pad del (gas_events_step fuel C fn.fn_name i s ++ (gas_events_block fuel C fn.fn_name bb u1 ++ tail)) s.vs_gas_readings t.vs_gas_readings` by
    metis_tac[APPEND_ASSOC] >>
  `gas_event_pad del (gas_events_block fuel C fn.fn_name bb u1 ++ tail) u1.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `gas_event_pad del (gas_events_step _ _ _ _ _ ++ _) _ _`
       (mp_tac o MATCH_MP (iffLR (SPEC_ALL gas_event_pad_append))) >>
     qpat_assum `FILTER _ (gas_events_step _ _ _ _ _) = []` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `u1.vs_gas_readings = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp_tac std_ss [LENGTH,DROP_0]) >>
  `ctx_labels_bound C u1.vs_labels` by (simp[Abbr `u1`] >> metis_tac[ctx_labels_bound_step]) >>
  qpat_x_assum `!y. _ ==> !s. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (fs[get_instruction_def] >> decide_tac) >>
  disch_then (qspec_then `u1` mp_tac) >>
  impl_tac >- simp[Abbr `u1`] >>
  disch_then (qspecl_then [`t`,`j`,`tail`] mp_tac) >>
  impl_tac >- (simp[ETA_THM,Abbr `u1`]) >>
  qpat_assum `exec_block fuel C bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_block fuel C fn.fn_name bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[Abbr `u1`,FILTER_APPEND]
QED
Finalise ru45_block
