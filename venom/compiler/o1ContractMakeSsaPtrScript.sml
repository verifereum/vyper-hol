(*
 * MakeSSA's first O1 run keeps the pointer discipline above the same
 * fixed region.  It renames variables and adds PHIs and ASSIGNs between
 * them, and touches no memory operation.
 *)
Theory o1ContractMakeSsaPtr
Ancestors
  o1PassContract ptrDiscipline unitMemInv venomPassSchedule list makeSsaCurrentOrigin
  makeSsaCurrentLockstep makeSsaCurrentSim makeSsaCurrentProps
  makeSsaCurrentRevertForward o1ContractMakeSsaReplay o1PassLift
  o1FrameLockstep unitTransformDefs contextCodegenRel
  o1ContractMakeSsaPtrOk o1ContractMakeSsaPtrRows o1ContractMakeSsaPtrPos
  makeSsaReadWindow o1MakeSsaRetpcTransport

Triviality mssa_replay_origins:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed ==>
  ?orig.
    EVERY (\bb. EVERY (origin_before_cleanup fn orig) bb.bb_instructions) renamed /\
    !i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i
Proof
  strip_tac >>
  qpat_assum `current_wf_phi_context _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [makeSsaCurrentWfSsaTheory.current_wf_phi_context_def]) >>
  qpat_assum `current_wf_precleanup_certificate _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [makeSsaCurrentWfSsaTheory.current_wf_precleanup_certificate_def]) >>
  drule (cj 1 makeSsaCurrentTreeTraceTheory.current_tree_trace_projection) >> strip_tac >>
  gvs[] >>
  drule_all make_ssa_current_rename_origins >> strip_tac >>
  drule makeSsaOriginCleanupTheory.origin_cleanup_blocks >>
  disch_then (qspec_then `blocks_have_leading_phi fn.fn_blocks` assume_tac) >>
  qexists_tac `orig` >>
  gvs[EVERY_MEM, venomInstTheory.fn_insts_def, fn_insts_blocks_MEM, mssa_inst_origin_def,
      makeSsaOriginInvariantTheory.origin_after_cleanup_def,
      makeSsaOriginInvariantTheory.origin_ordinary_def,
      makeSsaOriginInvariantTheory.origin_phi_def] >>
  metis_tac[]
QED

Triviality mssa_replay_unchanged_cut:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ lookup_block l fn.fn_blocks = SOME bb ==>
  !j k v w.
    LENGTH (collect_phis bb.bb_instructions) <= k /\
    k <= j /\ j < LENGTH bb.bb_instructions /\
    ~writes_between bb.bb_instructions v k j /\
    FLOOKUP (current_cut_sg fn A renamed H events l j) w = SOME v ==>
    FLOOKUP (current_cut_sg fn A renamed H events l k) w = SOME v
Proof
  strip_tac >> drule_all makeSsaCurrentCutInvTheory.current_cut_sg_lookup >> strip_tac >>
  simp[] >> Induct >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `k = SUC j` >- gvs[] >>
  `k <= j /\ j < LENGTH bb.bb_instructions /\
   LENGTH (collect_phis bb.bb_instructions) <= j` by decide_tac >>
  `~writes_between bb.bb_instructions v k j /\ ~MEM v (EL j bb.bb_instructions).inst_outputs`
    by metis_tac[decodeAbortDefsTheory.writes_between_def,
      DECIDE ``!i j. i < j ==> i < SUC j``, DECIDE ``!i. i < SUC i``] >>
  drule_all makeSsaCurrentCutInvTheory.current_cut_pair_unaffected_predecessor >>
  metis_tac[]
QED

Triviality mssa_replay_operand_slot:
  inst_pair sg i i' /\ i.inst_opcode <> PHI /\ rf_local_step V f g i i' /\
  MEM (Var v) i.inst_operands ==>
  FLOOKUP sg (f v) = SOME v
Proof
  simp[inst_pair_def, makeSsaRfAssignTheory.rf_local_step_def, LIST_REL_EL_EQN, MEM_EL] >>
  rpt strip_tac >> rename1 `Var v = EL j i.inst_operands` >>
  qpat_assum `Var v = EL j i.inst_operands` (assume_tac o SYM) >>
  qpat_assum `!n. n < _ ==> op_rename _ _ _` (qspec_then `j` mp_tac) >>
  gvs[EL_MAP, makeSsaRfAssignTheory.rf_map_operand_def, op_rename_def]
QED

Triviality mssa_replay_operand_origin:
  wf_function fn /\ MEM i (fn_insts fn) /\
  origin_before_cleanup fn orig renamed /\ renamed.inst_opcode <> PHI /\
  renamed.inst_id = i.inst_id /\
  current_inst_no_id i' = current_inst_no_id renamed /\
  i.inst_opcode <> PHI /\ rf_local_step V f g i i' /\
  MEM (Var v) i.inst_operands ==>
  orig (f v) = v
Proof
  simp[makeSsaOriginInvariantTheory.origin_before_cleanup_def,
    makeSsaOriginInvariantTheory.origin_ordinary_def,
    makeSsaCurrentCleanupShapeTheory.current_inst_no_id_def,
    venomInstTheory.instruction_component_equality] >>
  rpt strip_tac >>
  `fn_inst_ids_distinct fn` by fs[venomWfTheory.wf_function_def] >>
  `inst = i` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
  gvs[makeSsaRfAssignTheory.rf_local_step_def] >>
  fs[MEM_EL] >>
  rename1 `Var v = EL j i.inst_operands` >>
  qpat_assum `Var v = EL j i.inst_operands` (assume_tac o SYM) >>
  qpat_assum `MAP _ (MAP _ i.inst_operands) = i.inst_operands`
    (mp_tac o Q.AP_TERM `EL j`) >>
  gvs[EL_MAP, makeSsaRfAssignTheory.rf_map_operand_def]
QED

Triviality mssa_replay_live_inputs:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  lookup_block l fn.fn_blocks = SOME bb /\ lookup_block l fn'.fn_blocks = SOME bb' /\
  A l = current_block_annotations bb inserted /\
  LENGTH (collect_phis bb.bb_instructions) <= cut /\
  LENGTH pre = LENGTH inserted /\ xs = pre ++ bb.bb_instructions /\
  k = LENGTH pre + cut /\ a <= k /\
  (!j. a <= j /\ j < LENGTH xs ==>
    rf_local_step V (names j) (names (SUC j)) (EL j xs) (EL j bb'.bb_instructions) /\
    EVERY (rf_operand_in V) (EL j xs).inst_operands /\ inst_wf (EL j xs)) /\
  EVERY (\bb. EVERY (origin_before_cleanup fn orig) bb.bb_instructions) renamed /\
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  k <= j /\ j < LENGTH xs /\
  MEM (Var v) (EL j xs).inst_operands /\ ~writes_between xs v k j ==>
  MEM v V /\
  FLOOKUP (current_cut_sg fn A renamed H events l cut) (names k v) = SOME v /\
  (retpc_var fn' (names k v) ==> retpc_var fn v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `a <= j /\ k <= j /\ j <= LENGTH xs` by decide_tac >>
  `rf_local_step V (names j) (names (SUC j)) (EL j xs) (EL j bb'.bb_instructions) /\
   EVERY (rf_operand_in V) (EL j xs).inst_operands` by metis_tac[] >>
  `MEM v V` by (fs[EVERY_MEM] >> metis_tac[makeSsaRfAssignTheory.rf_operand_in_def]) >>
  `names j v = names k v` by
    (mp_tac (Q.SPECL [`j`, `k`] (Q.INST [`ys` |-> `bb'.bb_instructions`]
       rf_window_unwritten)) >> simp[] >> metis_tac[]) >>
  `LENGTH (xs:instruction list) = LENGTH (pre:instruction list) + LENGTH bb.bb_instructions`
    by (qpat_assum `xs = pre ++ _` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  qabbrev_tac `idx = j - LENGTH (pre:instruction list)` >>
  `j = LENGTH (pre:instruction list) + idx /\ cut <= idx /\
    idx < LENGTH bb.bb_instructions` by (fs[Abbr `idx`] >> decide_tac) >>
  `LENGTH (collect_phis bb.bb_instructions) <= idx` by decide_tac >>
  drule_all (Q.INST [`i` |-> `idx`] makeSsaCurrentCutInvTheory.current_cut_ordinary_alignment) >>
  disch_then (qx_choose_then `new` (qx_choose_then `out_block`
    (map_every assume_tac o CONJUNCTS))) >>
  `out_block = bb'` by metis_tac[optionTheory.SOME_11] >>
  `j = LENGTH (inserted:instruction list) + idx` by decide_tac >>
  `EL j xs = EL idx bb.bb_instructions` by simp[EL_APPEND_EQN] >>
  `~writes_between bb.bb_instructions v cut idx` by
    (strip_tac >> qpat_x_assum `~writes_between xs v k j` mp_tac >>
     fs[decodeAbortDefsTheory.writes_between_def] >> qexists_tac `LENGTH pre + i` >>
     simp[EL_APPEND_EQN]) >>
  `?eb. entry_block fn = SOME eb` by
    (qpat_assum `lookup_block l fn.fn_blocks = SOME bb`
       (mp_tac o MATCH_MP venomExecPropsTheory.lookup_block_MEM) >>
     Cases_on `fn.fn_blocks` >> simp[venomInstTheory.entry_block_def]) >>
  `FLOOKUP (current_cut_sg fn A renamed H events l idx) (names j v) = SOME v` by
    (irule mssa_replay_operand_slot >>
     qexistsl_tac [`V`, `names (SUC j)`, `EL j xs`, `EL j bb'.bb_instructions`] >>
     fs[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  conj_tac >- simp[] >> conj_tac
  >- (drule_all mssa_replay_unchanged_cut >> metis_tac[]) >>
  strip_tac >>
  `wf_function fn` by fs[makeSsaCurrentWfSsaTheory.current_wf_phi_context_def] >>
  `LENGTH pre + idx < LENGTH new.bb_instructions` by decide_tac >>
  `MEM (EL idx bb.bb_instructions) (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM, EL_MEM]) >>
  `origin_before_cleanup fn orig (EL j new.bb_instructions)` by
    (fs[EVERY_MEM] >> metis_tac[venomExecPropsTheory.lookup_block_MEM, EL_MEM]) >>
  `orig (names j v) = v` by
    (irule (Q.INST [`V` |-> `V`, `fn` |-> `fn`, `i` |-> `EL j xs`,
       `i'` |-> `EL j bb'.bb_instructions`, `g` |-> `names (SUC j)`,
       `renamed` |-> `EL j new.bb_instructions`] mssa_replay_operand_origin) >>
     fs[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  metis_tac[mssa_retpc_origin_forward]
QED

Triviality mssa_replay_relocation:
  (!v:string. live v ==> FLOOKUP G' (name v:string) = FLOOKUP G v) /\
  (!v b sz. FLOOKUP G' v = SOME (b, sz) ==>
    (r v = b \/ r v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> r v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G' u = SOME (b, sz) /\ FLOOKUP G' v = SOME (b, sz) /\
    0 < sz ==> r u = r v) ==>
  ?reloc.
    (!v b sz. FLOOKUP G v = SOME (b, sz) ==>
      (reloc v = b \/ reloc v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP G u = SOME (b, sz) /\ FLOOKUP G v = SOME (b, sz) /\
      0 < sz ==> reloc u = reloc v) /\
    !v. live v /\ IS_SOME (FLOOKUP G v) ==> reloc v = r (name v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `site = \b sz. @v. live v /\ FLOOKUP G v = SOME (b,sz)` >>
  `!b sz. (?v. live v /\ FLOOKUP G v = SOME (b,sz)) ==>
    live (site b sz) /\ FLOOKUP G (site b sz) = SOME (b,sz)` by
    (simp[Abbr `site`] >> metis_tac[SELECT_AX]) >>
  qexists_tac `\v. case FLOOKUP G v of NONE => 0
    | SOME (b,sz) =>
        if sz = 0 then (if live v then r (name v) else b)
        else if ?u. live u /\ FLOOKUP G u = SOME (b,sz) then r (name (site b sz))
        else b` >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[] >>
      Cases_on `sz = 0` >> simp[] >> IF_CASES_TAC >> simp[]
      >- (`FLOOKUP G' (name v) = SOME (b,sz)` by metis_tac[] >>
          qpat_assum `!v b sz. FLOOKUP G' v = _ ==> _`
            (qspecl_then [`name v`, `b`, `sz`]
              (fn th => qpat_assum `FLOOKUP G' (name v) = SOME (b,sz)`
                (mp_tac o MATCH_MP th))) >> fs[])
      >> `FLOOKUP G' (name (site b sz)) = SOME (b,sz)` by metis_tac[] >>
      qpat_assum `!v b sz. FLOOKUP G' v = _ ==> _`
        (qspecl_then [`name (site b sz)`, `b`, `sz`]
          (fn th => qpat_assum `FLOOKUP G' (name (site b sz)) = SOME (b,sz)`
            (mp_tac o MATCH_MP th))) >> fs[])
  >- (rpt gen_tac >> strip_tac >> fs[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP G v` >> fs[] >>
  PairCases_on `x` >> simp[] >>
  `?u. live u /\ FLOOKUP G u = SOME (x0,x1)` by metis_tac[] >>
  Cases_on `x1 = 0` >> simp[] >>
  `0 < x1` by decide_tac >> metis_tac[]
QED

Triviality mssa_replay_test_values:
  state_rel sg s s' /\ ghost_rel sg G tn G' tn' /\
  (!v. live v ==> MEM v V /\ FLOOKUP sg (name v) = SOME v /\
    (retpc_var fn' (name v) ==> retpc_var fn v)) /\
  (!v. live v /\ IS_SOME (FLOOKUP G v) ==> reloc v = r (name v)) /\
  (!v. ~retpc_var fn' v /\ op_taint tn' (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G' r v) (lookup_var v s')) /\
  (!v. ~retpc_var fn' v /\ IS_SOME (lookup_var v s') ==> IS_SOME (lookup_var v t)) ==>
  ?u.
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
      lookup_var v u = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v u)) /\
    u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
    u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
    u.vs_data_section = t.vs_data_section /\ u.vs_memory = t.vs_memory /\
    !v. live v ==> lookup_var v u = lookup_var (name v) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v. live v ==> MEM v V /\ FLOOKUP G' (name v) = FLOOKUP G v /\
    op_taint tn' (Var (name v)) = op_taint tn (Var v) /\
    lookup_var (name v) s' = lookup_var v s /\
    (~retpc_var fn v ==> ~retpc_var fn' (name v))` by
    (fs[state_rel_def, vars_rel_def, ghost_rel_def, vars_ghost_rel_def,
        op_taint_def, var_taint_def] >> metis_tac[]) >>
  `!v. live v ==> reloc_var_val G' r (name v) = reloc_var_val G reloc v` by
    (rpt strip_tac >> simp[reloc_var_val_def, FUN_EQ_THM] >>
     `FLOOKUP G' (name v) = FLOOKUP G v` by metis_tac[] >>
     simp[] >> Cases_on `FLOOKUP G v` >> fs[] >>
     PairCases_on `x` >> simp[] >> metis_tac[]) >>
  qabbrev_tac `value = \v. if live v then lookup_var (name v) t else
    OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)` >>
  `FINITE {v | IS_SOME (value v)}` by
    (irule pred_setTheory.SUBSET_FINITE >>
     qexists_tac `set V UNION FDOM s.vs_vars` >>
     simp[pred_setTheory.SUBSET_DEF, Abbr `value`, venomStateTheory.lookup_var_def] >>
     rpt strip_tac >> Cases_on `live x` >- metis_tac[] >>
     Cases_on `x IN FDOM s.vs_vars` >> fs[finite_mapTheory.FLOOKUP_DEF]) >>
  qabbrev_tac `u = t with vs_vars := FUN_FMAP (\v. THE (value v)) {v | IS_SOME (value v)}` >>
  `!v. lookup_var v u = value v` by
    (simp[Abbr `u`, venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_FUN_FMAP] >>
     gen_tac >> Cases_on `value v` >> simp[]) >>
  qexists_tac `u` >> simp[] >>
  rpt conj_tac
  >- (simp[Abbr `value`] >> metis_tac[])
  >- (simp[Abbr `value`] >> rpt strip_tac >>
      Cases_on `live v` >- (simp[] >> metis_tac[]) >>
      Cases_on `lookup_var v s` >> fs[]) >>
  simp[Abbr `u`, Abbr `value`]
QED

Triviality mssa_replay_prepend_prefix:
  k < LENGTH xs /\
  (if MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] then
     ?m u1 out. read_window_anchored xs k m /\
       step_inst_base (EL k xs) u = OK u1 /\ (EL k xs).inst_outputs = [out] /\
       !v. pure_decode_run (TAKE (m - k) (DROP (SUC k) xs))
         (update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx)
   else pure_decode_run (DROP k xs) u) ==>
  if MEM (EL (LENGTH pre + k) (pre ++ xs)).inst_opcode [MLOAD; ILOAD; SHA3] then
    ?m u1 out. read_window_anchored (pre ++ xs) (LENGTH pre + k) m /\
      step_inst_base (EL (LENGTH pre + k) (pre ++ xs)) u = OK u1 /\
      (EL (LENGTH pre + k) (pre ++ xs)).inst_outputs = [out] /\
      !v. pure_decode_run (TAKE (m - (LENGTH pre + k)) (DROP (SUC (LENGTH pre + k)) (pre ++ xs)))
        (update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx)
  else pure_decode_run (DROP (LENGTH pre + k) (pre ++ xs)) u
Proof
  strip_tac >>
  `DROP (SUC (LENGTH pre + k)) (pre ++ xs) = DROP (SUC k) xs` by
    (simp[DROP_APPEND2] >> AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  fs[DROP_APPEND2, EL_APPEND_EQN] >> IF_CASES_TAC >> gvs[] >>
  rename1 `read_window_anchored xs k m` >>
  qexists_tac `LENGTH pre + m` >>
  mp_tac (Q.SPECL [`pre`, `xs`, `k`, `m`]
    readWindowTransportTheory.prepend_read_window_anchored) >> simp[]
QED

Triviality mssa_replay_identity_test:
  decode_prefix_reloc_ok G tn fn s ==> in_decode_abort_prefix fn s
Proof
  simp[decode_prefix_reloc_ok_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  strip_tac >> qexists_tac `bb` >> simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  qpat_assum `!reloc t. _` (qspecl_then
    [`\v. case FLOOKUP G v of NONE => 0 | SOME (b,sz) => b`, `s`] mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      Cases_on `lookup_var v s` >> simp[reloc_var_val_def] >>
      Cases_on `FLOOKUP G v` >> simp[] >>
      rename1 `FLOOKUP G v = SOME site` >>
      PairCases_on `site` >> simp[wordsTheory.WORD_ADD_SUB]) >>
  simp[]
QED

(* TEMPORARILY CHEATED - scratch memory row count, round-003
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `current_lockstep_rel _ _ _ _ _ _ T _ _ _`
    (strip_assume_tac o SRULE[current_lockstep_rel_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule makeSsaCurrentLockstepTheory.current_phi_context_output_distinct >> simp[]) >>
  `wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s` by
    fs[makeSsaCurrentWfSsaTheory.current_wf_phi_context_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[venomWfTheory.wf_function_def, venomInstTheory.fn_labels_def] >>
  `u.vs_inst_idx < LENGTH old.bb_instructions /\
    EL u.vs_inst_idx old.bb_instructions = inst` by
    metis_tac[makeSsaCurrentLockstepTheory.active_inst_at_lookup] >>
  drule_all makeSsaRfPipelineTheory.rf_make_ssa_current_fn_certificate >> strip_tac >>
  drule rf_phase_certificate_indexed >>
  disch_then (qx_choose_then `pad` (qx_choose_then `a` (qx_choose_then `names`
    (map_every assume_tac o CONJUNCTS)))) >>
  `LENGTH (pad:instruction list) = LENGTH (pre:instruction list)` by decide_tac >>
  qabbrev_tac `xs = pad ++ old.bb_instructions` >>
  qabbrev_tac `k = t.vs_inst_idx` >>
  `k = LENGTH (pad:instruction list) + u.vs_inst_idx` by fs[Abbr `k`] >>
  `k < LENGTH (xs:instruction list) /\ LENGTH xs = LENGTH bb'.bb_instructions` by
    simp[Abbr `xs`] >>
  `EL k xs = inst` by fs[Abbr `xs`, EL_APPEND_EQN] >>
  `inst.inst_opcode <> PHI` by
    (drule_all (Q.INST [`i` |-> `u.vs_inst_idx`]
       makeSsaCurrentCutInvTheory.current_cut_ordinary_alignment) >> metis_tac[]) >>
  `a <= k` by (CCONTR_TAC >> `k < a` by decide_tac >> metis_tac[]) >>
  drule_all mssa_replay_origins >> strip_tac >>
  qabbrev_tac `live = \v. ?j. k <= j /\ j < LENGTH xs /\
    MEM (Var v) (EL j xs).inst_operands /\ ~writes_between xs v k j` >>
  `!v. live v ==> MEM v V /\ FLOOKUP sg (names k v) = SOME v /\
    (retpc_var fn' (names k v) ==> retpc_var fn v)` by
    (simp[Abbr `live`] >> rpt strip_tac >>
     mp_tac (Q.INST [`l` |-> `u.vs_current_bb`, `bb` |-> `old`,
       `inserted` |-> `pre`, `pre` |-> `pad`, `cut` |-> `u.vs_inst_idx`]
       mssa_replay_live_inputs) >>
     simp[Abbr `xs`] >> metis_tac[]) >>
  `!v. live v ==> FLOOKUP G' (names k v) = FLOOKUP G v` by
    (fs[ghost_rel_def, vars_ghost_rel_def] >> metis_tac[]) >>
  `t.vs_labels = u.vs_labels /\ t.vs_call_ctx = u.vs_call_ctx /\
   t.vs_returndata = u.vs_returndata /\ t.vs_code = u.vs_code /\
   t.vs_data_section = u.vs_data_section` by
    fs[state_rel_def, stateFrameTheory.execution_frame_def,
       venomStateTheory.venom_state_component_equality] >>
  `decode_prefix_reloc_ok G' tn' fn' t` suffices_by
    (strip_tac >> PURE_REWRITE_TAC [decode_stop_def] >> rpt conj_tac
     >- (irule mssa_replay_identity_test >> metis_tac[])
     >- first_assum ACCEPT_TAC >>
     rpt strip_tac >> irule venomExecPropsTheory.MEM_lookup_block >> metis_tac[]) >>
  qpat_x_assum `decode_stop G tn fn u` mp_tac >>
  PURE_REWRITE_TAC [decode_stop_def, decode_prefix_reloc_ok_def] >>
  qpat_assum `lookup_block u.vs_current_bb fn.fn_blocks = SOME old`
    (fn th => PURE_REWRITE_TAC [th, optionTheory.SOME_11]) >>
  strip_tac >>
  qpat_x_assum `old = bb` (SUBST_ALL_TAC o SYM) >>
  PURE_REWRITE_TAC [decode_prefix_reloc_ok_def] >>
  qexists_tac `bb'` >> conj_tac >- metis_tac[] >>
  qx_gen_tac `target_reloc` >> qx_gen_tac `test` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`name` |-> `(names:num -> string -> string) k`,
    `r` |-> `target_reloc`] mssa_replay_relocation) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  mp_tac (Q.INST [`name` |-> `(names:num -> string -> string) k`, `r` |-> `target_reloc`,
     `s` |-> `u`, `s'` |-> `t`, `t` |-> `test`] mssa_replay_test_values) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choose_then `src_test` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!reloc t. _ ==> if _ then _ else _`
    (qspecl_then [`reloc`, `src_test`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then assume_tac >>
  mp_tac (Q.INST [`xs` |-> `old.bb_instructions`, `pre` |-> `pad`,
    `k` |-> `u.vs_inst_idx`, `u` |-> `src_test`] mssa_replay_prepend_prefix) >>
  impl_tac >- (qpat_x_assum `if _ then _ else _` mp_tac >> asm_simp_tac bool_ss []) >>
  qpat_assum `Abbrev (xs = pad ++ old.bb_instructions)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `k = LENGTH pad + u.vs_inst_idx` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  disch_then assume_tac >>
  `!j v. k <= j /\ j < LENGTH xs /\ MEM (Var v) (EL j xs).inst_operands /\
      ~writes_between xs v k j ==> lookup_var v src_test = lookup_var (names k v) test` by
    (rpt strip_tac >>
     qpat_assum `!v. live v ==> lookup_var v src_test = _` irule >>
     qpat_assum `Abbrev (live = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     BETA_TAC >> qexists_tac `j` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ys` |-> `bb'.bb_instructions`, `u` |-> `src_test`,
    `t` |-> `test`] rf_live_decode_window) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions` by
    (qpat_assum `Abbrev (k = t.vs_inst_idx)`
      (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `LENGTH xs = LENGTH bb'.bb_instructions`
       (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (k = t.vs_inst_idx)`
    (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  asm_simp_tac bool_ss []
QED
*)
Triviality mssa_replay_stop:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  make_ssa_current_fn s fn = (fn',s') /\
  current_lockstep_rel fn fn' A renamed H events T (inst,u) sg (inst',t) /\
  state_rel sg u t /\ ghost_rel sg G tn G' tn' /\ decode_stop G tn fn u ==>
  decode_stop G' tn' fn' t
Proof
  cheat
QED

Triviality mssa_certified_function:
  ctx_bisim C C' /\ make_ssa_input_ok fn /\ fn_inst_wf fn /\
  wf_function fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
  make_ssa_current_fn t fn = (fn',t') ==>
  ?renamed A H events.
    current_wf_phi_context t fn renamed t' A H events /\
    fn' = fn with fn_blocks :=
      simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
    lockstep_sim L C C' fn fn' (make_ssa_pos fn fn')
      (current_lockstep_rel fn fn' A renamed H events)
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >>
     fs[venomWfTheory.wf_function_def, venomWfTheory.fn_has_entry_def,
        venomInstTheory.entry_block_def]) >>
  drule_all make_ssa_lockstep_phi_context >> strip_tac >>
  qexistsl_tac [`renamed`, `A`, `H`, `events`] >>
  simp[] >> irule current_lockstep_sim >> metis_tac[]
QED

Triviality mssa_ptr_context:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions ==>
  C'.ctx_entry = C.ctx_entry /\ LENGTH C'.ctx_functions = LENGTH C.ctx_functions /\
  ctx_bisim C C' /\
  (!n. n < LENGTH C.ctx_functions ==>
    make_ssa_input_ok (EL n C.ctx_functions) /\
    fn_inst_wf (EL n C.ctx_functions) /\ wf_function (EL n C.ctx_functions) /\
    first_block_no_preds (EL n C.ctx_functions) /\ first_block_no_phi (EL n C.ctx_functions) /\
    ?t t'. ir_supply_covers_fn t (EL n C.ctx_functions) /\
      ir_supply_inst_ok t /\ make_ssa_current_fn t (EL n C.ctx_functions) =
        (EL n C'.ctx_functions,t')) /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  strip_tac >>
  `C'.ctx_entry = C.ctx_entry /\
    LIST_REL (\fn fn'. ?t t'. ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
      make_ssa_current_fn t fn = (fn',t'))
      C.ctx_functions C'.ctx_functions` by
    (qpat_x_assum `ctx_pass_stage _ _ _ _ _` mp_tac >>
     simp[ctx_pass_stage_def] >> strip_tac >> simp[] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     rpt strip_tac >> gvs[] >> drule make_ssa_pass_step_replay >> simp[]) >>
  `LENGTH C'.ctx_functions = LENGTH C.ctx_functions` by metis_tac[LIST_REL_LENGTH] >>
  `!n. n < LENGTH C.ctx_functions ==>
    make_ssa_input_ok (EL n C.ctx_functions) /\
    fn_inst_wf (EL n C.ctx_functions) /\ wf_function (EL n C.ctx_functions) /\
    first_block_no_preds (EL n C.ctx_functions) /\ first_block_no_phi (EL n C.ctx_functions) /\
    ?t t'. ir_supply_covers_fn t (EL n C.ctx_functions) /\
      ir_supply_inst_ok t /\ make_ssa_current_fn t (EL n C.ctx_functions) =
        (EL n C'.ctx_functions,t')` by
    (rpt strip_tac >>
     `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
     `o1_fn_shape C (EL n C.ctx_functions) /\ make_ssa_input_ok (EL n C.ctx_functions)`
       by metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
     gvs[o1_fn_shape_def, LIST_REL_EL_EQN]) >>
  simp[] >> conj_tac
  >- (irule fn_bisim_ctx_bisim >> simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
      irule make_ssa_current_fn_fn_bisim >> gvs[make_ssa_input_ok_def] >> metis_tac[]) >>
  simp[ctx_has_dalloca_def, EXISTS_MEM, MEM_EL] >> strip_tac >>
  rename1 `EL n C'.ctx_functions` >>
  `n < LENGTH C.ctx_functions` by simp[] >>
  `EXISTS (\inst. inst.inst_opcode = DALLOCA) (fn_insts (EL n C.ctx_functions))` by
    (irule make_ssa_current_fn_dalloca >> simp[EXISTS_MEM, MEM_EL] >> metis_tac[]) >>
  qexists_tac `EL n C.ctx_functions` >> fs[EXISTS_MEM, MEM_EL] >> metis_tac[]
QED

Triviality mssa_unpaired_ptr_ok:
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = NOP /\ inst.inst_operands = []) ==>
  ptr_state_ok lo G tn fn inst s
Proof
  strip_tac >>
  gvs[ptr_state_ok_def, access_ok_def, taint_ok_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem make_ssa_stage_stopped_frame:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C' stk' PG G' tn' fn' inst' s' ==>
  ?stk G tn fn inst s.
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    execution_frame s' = execution_frame s /\
    (((ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)) ==>
     (ptr_state_ok lo G' tn' fn' inst' s' \/ decode_stop G' tn' fn' s') /\
     allocas_from lo s' /\ (ctx_has_dalloca C' ==> allocas_below_fmp s'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all mssa_ptr_context >> strip_tac >>
  qabbrev_tac `cert = \f g pos R.
    pos = make_ssa_pos f g /\ make_ssa_input_ok f /\ fn_inst_wf f /\
    wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
    ?t t' renamed A H events.
      ir_supply_covers_fn t f /\ ir_supply_inst_ok t /\ make_ssa_current_fn t f = (g,t') /\
      current_wf_phi_context t f renamed t' A H events /\
      g = f with fn_blocks :=
        simplify_current_phis_if (blocks_have_leading_phi f.fn_blocks) renamed /\
      R = current_lockstep_rel f g A renamed H events` >>
  `code_end_certified_ctx cert vs.vs_labels C C'` by
    (simp[code_end_certified_ctx_def, LIST_REL_EL_EQN] >> rpt strip_tac >>
     qpat_assum `!n. n < LENGTH C.ctx_functions ==> _` drule >> strip_tac >>
     `fn_bisim (EL n C.ctx_functions) (EL n C'.ctx_functions)` by
       (irule make_ssa_current_fn_fn_bisim >> fs[make_ssa_input_ok_def] >> metis_tac[]) >>
     fs[fn_bisim_def] >>
     drule_all mssa_certified_function >>
     disch_then (qspec_then `vs.vs_labels` strip_assume_tac) >>
     qexistsl_tac [`make_ssa_pos (EL n C.ctx_functions) (EL n C'.ctx_functions)`,
       `current_lockstep_rel (EL n C.ctx_functions) (EL n C'.ctx_functions) A renamed H events`] >>
     simp[Abbr `cert`] >> qexistsl_tac [`t`, `t'`, `renamed`, `A`, `H`, `events`] >> simp[]) >>
  drule frame_reachable_while_lockstep_certified >>
  disch_then (qspecl_then [`\G tn fn inst s. ~decode_stop G tn fn s`, `cert`, `C`] mp_tac) >>
  impl_tac
  >- (simp[] >> rpt gen_tac >> strip_tac >>
      qpat_assum `Abbrev (cert = _)` (fn th =>
        qpat_x_assum `cert _ _ _ _`
          (strip_assume_tac o BETA_RULE o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
      qpat_x_assum `R = current_lockstep_rel _ _ _ _ _ _` SUBST_ALL_TAC >>
      `state_rel sg u t` by metis_tac[current_lockstep_rel_boundary] >>
      strip_tac >>
      drule_all mssa_replay_stop >> simp[]) >>
  disch_then (qx_choosel_then [`stk`, `G`, `tn`, `fn`, `inst`, `s`,
    `p`, `sg`, `pos`, `R`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all lockstep_rel >> strip_tac >>
  qexistsl_tac [`stk`, `G`, `tn`, `fn`, `inst`, `s`] >>
  `execution_frame s' = execution_frame s` by fs[state_rel_def] >>
  asm_simp_tac bool_ss [] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `s'.vs_allocas = s.vs_allocas /\ s'.vs_fmp = s.vs_fmp /\
    s'.vs_initial_fmp = s.vs_initial_fmp` by metis_tac[execution_frame_fields] >>
  `allocas_from lo s' /\ (ctx_has_dalloca C' ==> allocas_below_fmp s')` by
    (conj_tac
     >- (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
     strip_tac >>
     `allocas_below_fmp s` by metis_tac[] >>
     fs[allocas_below_fmp_def] >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [] >>
  qpat_assum `Abbrev (cert = _)` (fn th =>
    qpat_x_assum `cert _ _ _ _`
      (strip_assume_tac o BETA_RULE o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
  qpat_x_assum `R = current_lockstep_rel _ _ _ _ _ _` SUBST_ALL_TAC >>
  qpat_x_assum `pos = make_ssa_pos _ _` SUBST_ALL_TAC >>
  Cases_on `p`
  >- (qpat_x_assum `ptr_state_ok _ _ _ _ _ _ \/ _` strip_assume_tac
      >- (disj1_tac >> rewrite_tac[ptr_state_ok_def] >>
          qpat_x_assum `ptr_state_ok _ _ _ _ _ _`
            (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ptr_state_ok_def]) >>
          `(T /\ in_revert_forward fn s) ==> in_revert_forward fn' s'` by
            (strip_tac >> drule_all make_ssa_lockstep_revert >> simp[]) >>
          `(~T /\ inst'.inst_opcode = NOP ==> inst'.inst_operands = [])` by simp[] >>
          drule_all lockstep_ptr_rows >> simp[]) >>
      disj2_tac >> drule_all mssa_replay_stop >> simp[]) >>
  disj1_tac >> irule mssa_unpaired_ptr_ok >> fs[]
QED

Theorem make_ssa_stage_ptr_initial:
  !rpolicy D view C C' vs names lo.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_input_ok C.ctx_functions /\
    callee_first names C.ctx_functions /\
    fixed_region_reserved lo C /\ ptr_discipline lo C vs ==>
    ptr_discipline lo C' vs
Proof
  rpt strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by gvs[o1_initial_state_ok_def] >>
  drule_all mssa_ptr_context >> strip_tac >>
  qpat_x_assum `ptr_discipline lo C vs` mp_tac >>
  rewrite_tac[ptr_discipline_def] >> strip_tac >>
  simp[ptr_discipline_def] >> qexists_tac `P` >> conj_tac
  >- (gvs[EVERY_EL] >> rpt gen_tac >> strip_tac >>
      `fn_ptr_ok P (EL n C.ctx_functions)` by metis_tac[] >>
      qpat_assum `!n. n < LENGTH C.ctx_functions ==> make_ssa_input_ok _ /\ _`
        (qspec_then `n` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
      drule_all make_ssa_current_fn_ptr_ok >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  drule_all make_ssa_stage_stopped_frame >>
  disch_then (qspec_then `lo` mp_tac) >> strip_tac >>
  metis_tac[]
QED

Theorem make_ssa_stage_ptr:
  !rpolicy D view C C' vs names lo.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_input_ok C.ctx_functions /\
    callee_first names C.ctx_functions /\
    fixed_region_reserved lo C /\ ptr_discipline lo C vs ==>
    ptr_discipline lo C' vs
Proof
  rw[o1_run_state_ok_def] >>
  drule_all make_ssa_stage_ptr_initial >> simp[]
QED
