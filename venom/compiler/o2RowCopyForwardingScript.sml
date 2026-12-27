Theory o2RowCopyForwarding
Ancestors
  internalReturnCopyFwdDefs internalReturnCopyFwdPlan readonlyInvokeCopyFwdDefs
  readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs dfgAnalysisProps allocaRemapSSA
  venomFnInstsProofs venomInstIdsProps venomInst venomWf fmpRestoreCheck
  passSharedDefs list rich_list pair pred_set indexedLists While option
  o2PassContract o1PassContract o2UnitShapeDefs venomPassDispatcher venomPassSchedule
  cfgReachability cfgWf venomExecProofs ssaBlockTransport
  invokeCopyFwdDefiniteAssignment invokeCopyFwdOperandEdits invokeCopyFwdTransport
  venomState unitShapeDefs copyPhiVarOrigin venomWfProps irSupply
  o2WalkRetpcFrame o2WalkLabelPositions o2WalkCert o2WalkCertIntro o2WalkSsaOutputs
  o2UnitShapeProps o2FnRowCheck icfOutputsSingle dretDesugarDefs unitLabelMapIdentity
  o1ContractMakeSsaPtrOk lowerDloadPtrStatic[qualified,ignore_grammar]

(* A rewritten operand came from an unmarked variable. Its replacement
   carries neither a label nor an opaque return address. *)
Overload copy_walk_operand[local] = ``
  \(src:ir_function) carry a b.
    a = b \/
    (?v. a = Var v /\ (carry ==> ~retpc_var src v) /\
      (!l. b <> Label l) /\
      (carry ==> !w. b = Var w ==> MEM w (fn_ir_vars src) /\ ~retpc_var src w))``

Triviality copy_walk_operand_trans:
  copy_walk_operand src carry a b /\ copy_walk_operand src carry b c ==>
  copy_walk_operand src carry a c
Proof
  BETA_TAC >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality copy_walk_operand_list_trans:
  LIST_REL (copy_walk_operand src carry) a b /\ LIST_REL (copy_walk_operand src carry) b c ==>
  LIST_REL (copy_walk_operand src carry) a c
Proof
  strip_tac >>
  irule (MATCH_MP
    (BETA_RULE (Q.INST [`R` |-> `copy_walk_operand src carry`]
      (INST_TYPE [alpha |-> ``:operand``] LIST_REL_trans_same)))
    (Q.GENL [`a`, `b`, `c`] (BETA_RULE copy_walk_operand_trans))) >>
  goal_assum (drule_at Any) >> first_assum ACCEPT_TAC
QED

Triviality copy_walk_operand_list_labels:
  LIST_REL (copy_walk_operand src carry) a b ==> MAP get_label b = MAP get_label a
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  rpt strip_tac >>
  qpat_x_assum `!n. n < LENGTH a ==> _` (qspec_then `x` mp_tac) >> simp[] >> strip_tac >>
  gvs[get_label_def] >> Cases_on `EL x b` >> gvs[get_label_def]
QED

Triviality copy_walk_operand_list_fixed:
  LIST_REL (copy_walk_operand src carry) a b /\ (!v. ~MEM (Var v) a) ==> b = a
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE] >> rpt strip_tac >>
  qpat_x_assum `!n. n < LENGTH a ==> _` (qspec_then `x` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[EL_MEM]
QED

Triviality copy_walk_inst_wf:
  inst_wf i /\ i.inst_opcode <> DRET /\
  (i.inst_opcode = PHI ==> ops = i.inst_operands) /\
  LIST_REL (copy_walk_operand src carry) i.inst_operands ops ==>
  inst_wf (i with inst_operands := ops)
Proof
  strip_tac >>
  `LENGTH ops = LENGTH i.inst_operands` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `inst_wf i` mp_tac >>
  simp[inst_wf_def] >> Cases_on `i.inst_opcode` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  TRY (drule copy_walk_operand_list_fixed >> simp[] >> NO_TAC) >>
  drule copy_walk_operand_list_labels >>
  disch_then (mp_tac o AP_TERM ``EVERY (IS_SOME : string option -> bool)``) >>
  simp[EVERY_MAP, combinTheory.o_DEF]
QED
Triviality copy_row_alias_retpc:
  !live root v. ircf_alias live root v ==>
    ssa_form live /\ fn_inst_wf live ==> (retpc_var live v <=> retpc_var live root)
Proof
  ho_match_mp_tac ircf_alias_ind >> simp[] >> rpt strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `inst.inst_operands = [Var v]` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_operands` >> gvs[]) >>
  `retpc_var live v <=> retpc_var live root` by metis_tac[] >>
  qpat_x_assum `retpc_var live v <=> retpc_var live root`
    (fn th => GEN_REWRITE_TAC RAND_CONV empty_rewrites [GSYM th]) >>
  rename1 `inst.inst_outputs = [out]` >>
  eq_tac
  >- (disch_then (mp_tac o REWRITE_RULE [retpc_var_def]) >>
      simp[Once copy_phi_var_cases] >> strip_tac >>
      `inst' = inst` by metis_tac[ssa_unique_output, MEM] >>
      gvs[retpc_var_def]) >>
  metis_tac[retpc_var_def, cj 2 copy_phi_var_rules, MEM]
QED

Triviality copy_row_alloca_no_retpc:
  ssa_form live /\ dfg_get_def (dfg_build_function live) root = SOME allocation /\
  icf_is_alloca allocation ==> ~retpc_var live root
Proof
  strip_tac >> strip_tac >> fs[retpc_var_def] >>
  drule copy_phi_var_has_writer >> strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  `allocation = inst` by metis_tac[ssa_unique_output] >>
  gvs[icf_is_alloca_def]
QED

Triviality copy_row_ircf_rewrite_no_retpc:
  ssa_form live /\ fn_inst_wf live /\
  dfg_get_def (dfg_build_function live) src = SOME si /\ icf_is_alloca si /\
  dfg_get_def (dfg_build_function live) dst = SOME di /\ icf_is_alloca di /\
  icf_collect_aliases md (dfg_build_function live) dst = SOME aliases ==>
  ~retpc_var live src /\ !v. v IN aliases ==> ~retpc_var live v
Proof
  strip_tac >>
  `~retpc_var live src /\ ~retpc_var live dst` by metis_tac[copy_row_alloca_no_retpc] >>
  drule icf_collect_aliases_ircf_alias >> simp[] >>
  metis_tac[copy_row_alias_retpc]
QED

Triviality copy_row_alias_root_var:
  !live root v. ircf_alias live root v ==>
    root = v \/ MEM root (fn_ir_vars live)
Proof
  ho_match_mp_tac ircf_alias_ind >> simp[] >> rpt strip_tac >> gvs[] >>
  simp[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
  metis_tac[fn_insts_mem_block]
QED

Triviality ricf_copy_row_source_op:
  ricf_event_ok edit bb /\
  (ricf_event_copy edit bb).inst_operands = [Var dst; src; sz] ==>
  ricf_event_source edit bb = src \/
  ?u v. src = Var u /\ ricf_event_source edit bb = Var v /\
        icf_assign_root edit.rfe_ctx.icf_multi_defined edit.rfe_ctx.icf_dfg {} u = SOME v
Proof
  rpt strip_tac >>
  Cases_on `edit.rfe_source`
  >- fs[ricf_event_copy_def, ricf_event_source_def] >>
  fs[ricf_event_source_def] >>
  qpat_x_assum `ricf_event_ok _ _`
    (mp_tac o REWRITE_RULE [ricf_event_ok_def, ricf_try_forward_def]) >>
  fs[ricf_event_copy_def] >> strip_tac >> gvs[AllCaseEqs()] >>
  Cases_on `src` >> gvs[icf_assign_root_op_def, AllCaseEqs()]
QED

Triviality ricf_copy_row_no_opaque_source:
  ricf_event_ok edit bb /\ edit.rfe_ctx.icf_dfg = dfg_build_function live /\
  MEM bb live.fn_blocks /\
  (carry ==> ssa_form live /\ fn_inst_wf live /\ opaque_use_ok live) /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts live) ==>
  (!l. ricf_event_source edit bb <> Label l) /\
  (carry ==> !v. ricf_event_source edit bb = Var v ==>
       MEM v (fn_ir_vars live) /\ ~retpc_var live v)
Proof
  strip_tac >>
  drule_then strip_assume_tac ricf_event_copy_shape >>
  `MEM (ricf_event_copy edit bb) (fn_insts live)` by
    (simp[ricf_event_copy_def] >> metis_tac[MEM_fn_insts, EL_MEM]) >>
  `inst_shape_ok_at ShapeO2 (ricf_event_copy edit bb)` by fs[EVERY_MEM] >>
  `!l. src <> Label l` by
    (qpat_x_assum `inst_shape_ok_at ShapeO2 _` mp_tac >>
     simp[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def] >>
     Cases_on `src` >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  `carry ==> !v. src = Var v ==> ~retpc_var live v` by
    (rpt strip_tac >> fs[] >>
     `MEM (Var v) (ricf_event_copy edit bb).inst_operands` by simp[] >>
     drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  drule_all ricf_copy_row_source_op >> strip_tac
  >- (gvs[] >> rpt strip_tac >> fs[] >>
      irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> metis_tac[MEM]) >>
  simp[] >> strip_tac >> fs[] >>
  `ircf_alias live v u` by metis_tac[ircf_assign_root_alias] >>
  conj_tac
  >- (drule copy_row_alias_root_var >> strip_tac >> simp[] >>
      irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> metis_tac[MEM]) >>
  metis_tac[copy_row_alias_retpc]
QED

Triviality ricf_copy_row_site_alias:
  ricf_event_ok edit bb /\ edit.rfe_ctx.icf_dfg = dfg_build_function live /\
  MEM (ri,p) edit.rfe_sites ==>
  ?d di v. dfg_get_def (dfg_build_function live) d = SOME di /\ icf_is_alloca di /\
    ircf_alias live d v /\ MEM ri (fn_insts live) /\
    p < LENGTH ri.inst_operands /\ EL p ri.inst_operands = Var v
Proof
  simp[ricf_event_ok_def, ricf_try_forward_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `icf_collect_aliases _ _ _ = SOME aliases` >>
  `?v. MEM (v,ri,p) (icf_alias_use_positions (dfg_build_function live) aliases)` by
    (drule (INST_TYPE [alpha |-> ``:string``] ricf_sites_fold_origin) >>
     disch_then drule >> simp[]) >>
  drule icf_collect_aliases_ircf_alias >> strip_tac >>
  gvs[ircf_alias_use_positions_mem, icf_is_alloca_def] >> metis_tac[]
QED

Triviality copy_walk_operand_list_refl[simp]:
  LIST_REL (copy_walk_operand origin carry) xs xs
Proof
  simp[LIST_REL_refl]
QED

Overload copy_row_add_ok[local] = ``
  \i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]``

Overload copy_row_inst_edit[local] = ``
  \origin shaped carry protected (i:instruction) j.
    j.inst_id = i.inst_id /\
    j.inst_error_msg = i.inst_error_msg /\
    j.inst_alloc_pin = i.inst_alloc_pin /\
    (j.inst_opcode = i.inst_opcode \/ i.inst_opcode = MCOPY /\ j.inst_opcode = NOP) /\
    get_successors j = get_successors i /\
    (shaped ==>
       j.inst_outputs = i.inst_outputs /\
       (j.inst_opcode <> i.inst_opcode ==> j = mk_nop_inst i) /\
       (j.inst_opcode = i.inst_opcode ==>
         LIST_REL (copy_walk_operand origin carry) i.inst_operands j.inst_operands /\
         (i.inst_opcode = PHI ==> j = i))) /\
    (carry ==>
       (j.inst_opcode = SETFMP /\ (?v. i.inst_operands = [Var v] /\ protected v) ==>
         j.inst_operands = i.inst_operands) /\
       (copy_row_add_ok i ==> copy_row_add_ok j))``

Overload copy_row_block_phis[local] = ``
  \bb. FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions``

Overload copy_row_fn_edit[local] = ``
  \origin shaped carry protected f g.
    LIST_REL (copy_row_inst_edit origin shaped carry protected) (fn_insts f) (fn_insts g) /\
    MAP (\bb. (bb.bb_label, bb_succs bb)) g.fn_blocks =
    MAP (\bb. (bb.bb_label, bb_succs bb)) f.fn_blocks /\
    (EVERY bb_well_formed f.fn_blocks ==> EVERY bb_well_formed g.fn_blocks) /\
    (shaped ==> MAP copy_row_block_phis g.fn_blocks = MAP copy_row_block_phis f.fn_blocks)``

Triviality copy_row_inst_edit_trans:
  copy_row_inst_edit origin shaped carry protected a b /\ copy_row_inst_edit origin shaped carry protected b c ==>
  copy_row_inst_edit origin shaped carry protected a c
Proof
  strip_tac >> gvs[] >>
  Cases_on `shaped` >> Cases_on `carry` >> fs[] >>
  Cases_on `b.inst_opcode = a.inst_opcode` >>
  Cases_on `c.inst_opcode = b.inst_opcode` >>
  gvs[mk_nop_inst_def, instruction_component_equality] >>
  FIRST (map (fn flag => irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`carry` |-> flag] copy_walk_operand_list_trans))) [`T`, `F`]) >>
  metis_tac[]
QED

Triviality copy_row_fn_edit_trans:
  copy_row_fn_edit origin shaped carry protected f g /\ copy_row_fn_edit origin shaped carry protected g h ==>
  copy_row_fn_edit origin shaped carry protected f h
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (irule (MATCH_MP
    (BETA_RULE (Q.INST [`R` |-> `copy_row_inst_edit origin shaped carry protected`]
                 (INST_TYPE [alpha |-> ``:instruction``] LIST_REL_trans_same)))
    (Q.GENL [`a`, `b`, `c`] (BETA_RULE copy_row_inst_edit_trans))) >>
   goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  fs[]
QED

Triviality copy_row_block_succs:
  LIST_REL (copy_row_inst_edit origin shaped carry protected) bb.bb_instructions next.bb_instructions ==>
  bb_succs next = bb_succs bb
Proof
  rewrite_tac [bb_succs_def, LIST_REL_EL_EQN] >>
  Cases_on `bb.bb_instructions` >> Cases_on `next.bb_instructions` >>
  simp[LAST_EL] >> strip_tac >>
  rename1 `LENGTH old_tail = LENGTH new_tail` >>
  first_x_assum (qspec_then `LENGTH old_tail` mp_tac) >> fs[]
QED

Triviality copy_row_opcode_geometry:
  copy_row_inst_edit origin shaped carry protected i j ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j.inst_opcode = PHI <=> i.inst_opcode = PHI)
Proof
  strip_tac >> gvs[is_terminator_def]
QED

Triviality copy_row_block_wf:
  LIST_REL (copy_row_inst_edit origin shaped carry protected) bb.bb_instructions next.bb_instructions /\
  bb_well_formed bb ==> bb_well_formed next
Proof
  strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  `!i. i < LENGTH bb.bb_instructions ==>
     (is_terminator (EL i next.bb_instructions).inst_opcode <=>
      is_terminator (EL i bb.bb_instructions).inst_opcode) /\
     ((EL i next.bb_instructions).inst_opcode = PHI <=>
      (EL i bb.bb_instructions).inst_opcode = PHI)` by
    metis_tac[copy_row_opcode_geometry] >>
  `bb.bb_instructions <> [] /\ next.bb_instructions <> []` by
    (fs[bb_well_formed_def] >> metis_tac[LENGTH_NIL]) >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  gvs[bb_well_formed_def, LAST_EL] >> metis_tac[]
QED

Triviality copy_row_phi_filter:
  !xs ys. LIST_REL (copy_row_inst_edit origin T carry protected) xs ys ==>
  FILTER (\i. i.inst_opcode = PHI) ys = FILTER (\i. i.inst_opcode = PHI) xs
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >> gvs[]
QED

Triviality copy_row_block_edit:
  next.bb_label = bb.bb_label /\
  LIST_REL (copy_row_inst_edit origin shaped carry protected) bb.bb_instructions next.bb_instructions ==>
  copy_row_fn_edit origin shaped carry protected (f with fn_blocks := pre ++ [bb] ++ post)
    (f with fn_blocks := pre ++ [next] ++ post)
Proof
  BETA_TAC >> strip_tac >> drule (BETA_RULE copy_row_block_succs) >>
  drule LIST_REL_LENGTH >> strip_tac >> strip_tac >>
  simp[fn_insts_def, fn_insts_blocks_flat, fn_insts_blocks_def,
       LIST_REL_APPEND_EQ, LIST_REL_refl] >> fs[] >>
  conj_tac
  >- (strip_tac >> mp_tac (SPEC_ALL copy_row_block_wf) >> asm_simp_tac bool_ss []) >>
  strip_tac >> gvs[] >>
  mp_tac (Q.SPECL [`bb.bb_instructions`, `next.bb_instructions`] copy_row_phi_filter) >>
  BETA_TAC >> asm_simp_tac bool_ss []
QED

Triviality copy_row_edit_ids:
  LIST_REL (copy_row_inst_edit origin shaped carry protected) xs ys ==>
  MAP (\i. i.inst_id) ys = MAP (\i. i.inst_id) xs
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]
QED

Triviality copy_row_edit_outputs:
  LIST_REL (copy_row_inst_edit origin T carry protected) xs ys ==>
  MAP (\i. i.inst_outputs) ys = MAP (\i. i.inst_outputs) xs
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]
QED

Triviality copy_row_edit_dalloca:
  LIST_REL (copy_row_inst_edit origin T T protected) xs ys /\
  MEM i xs /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs ==>
  ?j. MEM j ys /\ j.inst_opcode = DALLOCA /\ MEM v j.inst_outputs
Proof
  rw[] >> drule_all_then strip_assume_tac LIST_REL_MEM_IMP >> gvs[] >> metis_tac[]
QED

Overload copy_row_mcopy_outputs[local] = ``
  \xs. EVERY (\i. i.inst_opcode = MCOPY ==> i.inst_outputs = []) xs``

Triviality copy_row_edit_filter_defs:
  !xs ys.
    LIST_REL (copy_row_inst_edit origin T T protected) xs ys ==>
    LIST_REL (copy_row_inst_edit origin T T protected)
      (FILTER (\i. MEM v i.inst_outputs) xs)
      (FILTER (\i. MEM v i.inst_outputs) ys)
Proof
  Induct >- simp[] >> gen_tac >> Cases >> simp[] >>
  rpt strip_tac >> gvs[] >> IF_CASES_TAC >> gvs[]
QED

Triviality copy_row_edit_syntax:
  copy_row_fn_edit f T T (\v. ?i. MEM i (fn_insts f) /\
      i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) f g /\
  pre_fmp_syntax_ok f ==> pre_fmp_syntax_ok g
Proof
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> strip_tac >> gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `(\i j. _) x inst` (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `inst.inst_opcode = x.inst_opcode ==> _` kall_tac >>
  qpat_x_assum `inst.inst_opcode <> x.inst_opcode ==> _` kall_tac >>
  gvs[pre_fmp_opcode_def] >>
  Cases_on `x.inst_operands` >> gvs[] >>
  rename1 `x.inst_operands = op::ops` >>
  Cases_on `ops` >> Cases_on `op` >> gvs[] >>
  rename1 `x.inst_operands = [Var v]` >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts f)` >> gvs[] >>
  rename1 `FILTER _ (fn_insts f) = allocation::rest` >>
  Cases_on `rest` >> gvs[] >>
  `?i. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs` by
    (`MEM allocation (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))` by simp[] >>
     fs[MEM_FILTER] >> metis_tac[]) >>
  `inst.inst_operands = [Var v]` by metis_tac[] >>
  mp_tac (Q.SPECL [`fn_insts f`, `fn_insts g`]
    (Q.INST [`origin` |-> `f`, `protected` |-> `\v. ?i. MEM i (fn_insts f) /\
         i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs`, `v` |-> `v`]
      copy_row_edit_filter_defs)) >>
  simp[] >> Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts g)` >> simp[] >>
  Cases_on `t` >> gvs[]
QED

Overload copy_row_unique_dalloca[local] = ``
  \live v. ?d. MEM d (fn_insts live) /\ d.inst_opcode = DALLOCA /\
               MEM v d.inst_outputs /\
               (!i. MEM i (fn_insts live) /\ MEM v i.inst_outputs ==> i = d)``

Triviality copy_row_alias_excludes_dalloca:
  copy_row_unique_dalloca live v /\
  dfg_get_def (dfg_build_function live) root = SOME allocation /\
  icf_is_alloca allocation /\
  icf_collect_aliases md (dfg_build_function live) root = SOME aliases ==>
  v NOTIN aliases
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  drule icf_collect_aliases_ircf_alias >> strip_tac >> gvs[] >>
  qpat_x_assum `ircf_alias _ _ _` (mp_tac o ONCE_REWRITE_RULE [ircf_alias_cases]) >>
  strip_tac
  >- (drule dfg_build_function_correct >> strip_tac >>
      `d = allocation` by metis_tac[] >>
      qpat_x_assum `d = allocation` SUBST_ALL_TAC >>
      fs[icf_is_alloca_def]) >>
  `d = inst` by metis_tac[MEM] >>
  qpat_x_assum `d = inst` SUBST_ALL_TAC >> fs[]
QED

Theorem ircf_try_forward_setfmp_single_writer:
  ircf_try_forward ctx bb k = SOME xs /\
  ctx.icf_dfg = dfg_build_function live /\
  n < LENGTH bb.bb_instructions /\
  (EL n bb.bb_instructions).inst_opcode = SETFMP /\
  (EL n bb.bb_instructions).inst_operands = [Var v] /\
  copy_row_unique_dalloca live v ==>
  EL n xs = EL n bb.bb_instructions
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_checks >>
  drule_then strip_assume_tac ircf_try_forward_update >>
  gvs[] >>
  `n <> k` by (strip_tac >> gvs[]) >>
  `v NOTIN dst_aliases` by metis_tac[copy_row_alias_excludes_dalloca] >>
  simp[EL_MAPi] >> IF_CASES_TAC >> fs[instruction_component_equality]
QED

Triviality ircf_copy_row_successors:
  get_successors
    (i with inst_operands :=
       MAP (\op. case op of Var v => if v IN aliases then Var root else op | _ => op)
         i.inst_operands) = get_successors i
Proof
  simp[get_successors_def, MAP_MAP_o, combinTheory.o_DEF] >>
  IF_CASES_TAC >> simp[] >>
  AP_TERM_TAC >> AP_TERM_TAC >>
  irule MAP_CONG >> simp[] >> Cases >> rw[get_label_def]
QED

Overload copy_row_cfg[local] = ``
  \f. MAP (\bb. (bb.bb_label, bb_succs bb)) f.fn_blocks``

Theorem copy_row_cfg_labels_edges:
  copy_row_cfg g = copy_row_cfg f ==>
  fn_labels g = fn_labels f /\ fn_cfg_edge g = fn_cfg_edge f
Proof
  BETA_TAC >> strip_tac >>
  conj_tac
  >- (qpat_x_assum `MAP _ _ = _`
        (mp_tac o AP_TERM ``MAP (FST : string # string list -> string)``) >>
      simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `!h a b. fn_cfg_edge h a b <=>
     ?ss. MEM (a,ss) (copy_row_cfg h) /\ MEM b ss` by
    (simp[fn_cfg_edge_def, MEM_MAP] >> metis_tac[]) >>
  asm_simp_tac bool_ss [FUN_EQ_THM]
QED

Triviality copy_row_edit_wf:
  copy_row_fn_edit origin shaped carry protected f g /\ wf_function f ==> wf_function g
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  fs[wf_function_def] >>
  rpt conj_tac
  >- (fs[fn_has_entry_def, fn_labels_def] >>
      metis_tac[MAP_EQ_NIL])
  >- fs[EVERY_MEM]
  >- (fs[fn_succs_closed_def] >> rpt strip_tac >>
      `fn_cfg_edge g bb.bb_label succ` by
        (pure_rewrite_tac [fn_cfg_edge_def] >> qexists_tac `bb` >> simp[]) >>
      metis_tac[fn_cfg_edge_def]) >>
  mp_tac (Q.INST [`xs` |-> `fn_insts f`, `ys` |-> `fn_insts g`] copy_row_edit_ids) >>
  BETA_TAC >> simp[] >>
  fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]
QED

Triviality copy_row_cfg_entry:
  fn_labels g = fn_labels f ==> fn_entry_label g = fn_entry_label f
Proof
  fs[fn_labels_def, fn_entry_label_def, entry_block_def] >>
  Cases_on `g.fn_blocks` >> Cases_on `f.fn_blocks` >> gvs[]
QED

Triviality copy_row_same_cfg_reachable:
  MAP (\bb. (bb.bb_label, bb_succs bb)) g.fn_blocks =
  MAP (\bb. (bb.bb_label, bb_succs bb)) f.fn_blocks /\
  all_reachable f ==>
  all_reachable g
Proof
  strip_tac >> drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  drule_all_then assume_tac copy_row_cfg_entry >>

  irule cfg_preserves_all_reachable >> qexists_tac `f` >> simp[]
QED

Triviality copy_row_use_available:
  def_dominates_uses f /\ MEM bb f.fn_blocks /\
  i < LENGTH bb.bb_instructions /\ (EL i bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
  def_available_at f bb (SOME (EL i bb.bb_instructions)) v
Proof
  simp[def_dominates_uses_def] >> strip_tac >>
  first_x_assum (qspecl_then [`bb`, `EL i bb.bb_instructions`] mp_tac) >>
  simp[EL_MEM]
QED

Overload copy_row_block_uses[local] = ``
  \f bb xs.
    (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = PHI ==>
      EL i xs = EL i bb.bb_instructions) /\
    (!i v. i < LENGTH xs /\ (EL i xs).inst_opcode <> PHI /\
      MEM (Var v) (EL i xs).inst_operands ==>
      def_available_at f bb (SOME (EL i bb.bb_instructions)) v)``

Triviality copy_row_root_use_available:
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  k <= n /\ n < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL k bb.bb_instructions).inst_operands /\
  icf_assign_root (icf_multi_defined_vars f) (dfg_build_function f) visited v = SOME root ==>
  def_available_at f bb (SOME (EL n bb.bb_instructions)) root
Proof
  strip_tac >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  `fn_inst_ids_distinct f` by metis_tac[wf_function_def] >>
  drule_all_then assume_tac icf_assign_root_available_at_later_inst >>
  irule def_on_all_paths_available >> fs[wf_ssa_def, all_reachable_def]
QED

Triviality copy_row_edit_uses:
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  LIST_REL (copy_row_inst_edit origin T T protected) bb.bb_instructions xs /\
  k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_opcode = MCOPY /\
  (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = PHI ==> EL i xs = EL i bb.bb_instructions) /\
  (!v. source = Var v ==>
    MEM (Var v) (EL k bb.bb_instructions).inst_operands \/
    ?src. MEM (Var src) (EL k bb.bb_instructions).inst_operands /\
      icf_assign_root (icf_multi_defined_vars f) (dfg_build_function f) {} src = SOME v) /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
    MEM (Var v) (EL i bb.bb_instructions).inst_operands \/ k < i /\ source = Var v) ==>
  copy_row_block_uses f bb xs
Proof
  BETA_TAC >> strip_tac >> conj_tac >- simp[] >>
  rpt strip_tac >>
  `i < LENGTH bb.bb_instructions` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `!i v. _` (qspecl_then [`i`, `v`] mp_tac) >> simp[] >>
  strip_tac
  >- (irule copy_row_use_available >> fs[wf_ssa_def] >>
      fs[LIST_REL_EL_EQN] >>
      qpat_x_assum `!n. _ ==> (EL n xs).inst_id = _ /\ _` (qspec_then `i` mp_tac) >>
      simp[] >> strip_tac >> gvs[]) >>
  qpat_x_assum `!v. source = Var v ==> _` (qspec_then `v` mp_tac) >>
  simp[] >> strip_tac
  >- (irule copy_row_root_use_available >> simp[] >>
      qexistsl [`k`, `v`, `{v}`] >>
      fs[wf_ssa_def, icf_multi_defined_vars_ssa, Once icf_assign_root_def]) >>
  irule copy_row_root_use_available >> simp[] >>
  qexistsl [`k`, `src`, `{}`] >> simp[]
QED

Triviality ircf_copy_row_uses:
  ircf_try_forward ctx bb k = SOME xs /\
  ctx.icf_dfg = dfg_build_function f /\ ctx.icf_multi_defined = {} /\
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  LIST_REL (copy_row_inst_edit origin T T protected) bb.bb_instructions xs ==>
  copy_row_block_uses f bb xs
Proof
  BETA_TAC >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  drule_all_then strip_assume_tac ircf_forwarded_operands >>
  irule (Q.INST [`k` |-> `k`, `protected` |-> `protected`, `source` |-> `Var root`] copy_row_edit_uses) >>
  fs[wf_ssa_def, icf_multi_defined_vars_ssa] >> metis_tac[]
QED

Triviality ricf_copy_row_uses:
  ricf_event_ok edit bb /\ edit.rfe_ctx.icf_dfg = dfg_build_function f /\
  edit.rfe_ctx.icf_multi_defined = {} /\
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  LIST_REL (copy_row_inst_edit origin T T protected) bb.bb_instructions
    (ricf_event_apply edit bb).bb_instructions ==>
  copy_row_block_uses f bb (ricf_event_apply edit bb).bb_instructions
Proof
  BETA_TAC >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  drule_all_then strip_assume_tac ricf_forwarded_operands >>
  mp_tac (Q.INST [`k` |-> `edit.rfe_index`, `protected` |-> `protected`,
    `xs` |-> `(ricf_event_apply edit bb).bb_instructions`,
    `source` |-> `ricf_event_source edit bb`] copy_row_edit_uses) >>
  fs[wf_ssa_def, icf_multi_defined_vars_ssa] >> metis_tac[]
QED

Overload copy_row_ssa_block[local] = ``
  \f bb next.
    next.bb_label = bb.bb_label /\
    (!i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==>
      ?j. MEM j next.bb_instructions /\ MEM v j.inst_outputs) /\
    (!i. MEM i next.bb_instructions /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions) /\
    (!n v. n < LENGTH next.bb_instructions /\
      (EL n next.bb_instructions).inst_opcode <> PHI /\
      MEM (Var v) (EL n next.bb_instructions).inst_operands ==>
      (?db di. MEM db f.fn_blocks /\ MEM di db.bb_instructions /\
        MEM v di.inst_outputs /\ db.bb_label <> bb.bb_label /\
        fn_dominates f db.bb_label bb.bb_label) \/
      (?j. j < n /\ MEM v (EL j next.bb_instructions).inst_outputs))``

Triviality copy_row_ssa_block_transport:
  wf_function f /\ MEM bb f.fn_blocks /\ next.bb_label = bb.bb_label /\
  LIST_REL (copy_row_inst_edit origin T T protected) bb.bb_instructions next.bb_instructions /\
  copy_row_block_uses f bb next.bb_instructions ==>
  copy_row_ssa_block f bb next
Proof
  simp[] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `MEM i next.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      res_tac >> gvs[] >> drule LIST_REL_LENGTH >> strip_tac >> simp[EL_MEM]) >>
  rpt strip_tac >>
  qpat_x_assum `!i v. _` (qspecl_then [`n`,`v`] mp_tac) >> simp[] >>
  simp[def_available_at_def] >> strip_tac >>
  Cases_on `def_bb.bb_label = bb.bb_label`
  >- (`def_bb = bb` by metis_tac[same_label_same_block] >> gvs[] >>
      `j = n` by
        (drule LIST_REL_LENGTH >> strip_tac >>
         metis_tac[inst_ids_el_eq, wf_function_def]) >>
      fs[] >> disj2_tac >> qexists_tac `i` >>
      qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      simp[] >> strip_tac >>
      first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
      strip_tac >> gvs[]) >>
  metis_tac[]
QED

Triviality copy_row_update_dominance:
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  copy_row_fn_edit origin T T protected f g /\
  LIST_REL (copy_row_inst_edit origin T T protected) bb.bb_instructions xs /\
  copy_row_block_uses f bb xs /\
  wf_function f /\ def_dominates_uses f /\ all_reachable f ==>
  def_dominates_uses g
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  drule_then assume_tac copy_row_cfg_entry >>
  irule block_transport_def_dominates_uses >> qexists_tac `f` >> simp[] >>
  `!b. MEM b f.fn_blocks ==> copy_row_ssa_block f b b` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`bb` |-> `b`, `next` |-> `b`] copy_row_ssa_block_transport) >>
     simp[LIST_REL_refl] >> metis_tac[copy_row_use_available]) >>
  `MEM bb f.fn_blocks` by simp[MEM_APPEND] >>
  `copy_row_ssa_block f bb (bb with bb_instructions := xs)` by
    (mp_tac (Q.INST [`next` |-> `bb with bb_instructions := xs`]
      copy_row_ssa_block_transport) >>
     impl_tac >- gvs[] >>
     disch_then ACCEPT_TAC) >>
  qabbrev_tac `rel = copy_row_ssa_block f` >>
  `LIST_REL rel f.fn_blocks g.fn_blocks` suffices_by simp[Abbr `rel`] >>
  `!b. MEM b f.fn_blocks ==> rel b b` by
    (qpat_x_assum `!b. MEM b f.fn_blocks ==> copy_row_ssa_block f b b` mp_tac >>
     simp[Abbr `rel`]) >>
  `rel bb (bb with bb_instructions := xs)` by
    (simp_tac bool_ss [Abbr `rel`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `LIST_REL rel pre pre /\ LIST_REL rel post post` by
    (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     first_x_assum irule >> simp[MEM_APPEND, EL_MEM]) >>
  simp[LIST_REL_APPEND_EQ]
QED

Overload copy_row_shape_live[local] = ``
  \live. fn_inst_wf live /\ no_dret live /\
    EVERY (inst_shape_ok_at ShapeO2) (fn_insts live) /\
    copy_row_mcopy_outputs (fn_insts live)``

Overload copy_row_cert_live[local] = ``
  \origin live.
    opaque_use_ok live /\
    (!v. retpc_var live v <=> retpc_var origin v) /\
    (!v. MEM v (fn_ir_vars live) ==> MEM v (fn_ir_vars origin))``

Triviality ircf_copy_row_step:
  ircf_try_forward ctx bb k = SOME xs /\
  ctx.icf_dfg = dfg_build_function live /\
  fn_inst_ids_distinct live /\ MEM bb live.fn_blocks /\
  (shaped ==> fn_inst_wf live) /\
  (shaped ==> copy_row_mcopy_outputs bb.bb_instructions) /\
  (carry ==> shaped /\ ssa_form live /\ copy_row_cert_live origin live) /\
  (carry ==> !v. protected v ==>
    ?i. MEM i (fn_insts live) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) ==>
  LIST_REL (copy_row_inst_edit origin shaped carry protected) bb.bb_instructions xs
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_checks >>
  drule_then strip_assume_tac ircf_try_forward_update >>
  gvs[] >>
  `carry ==> !v. protected v ==> v NOTIN dst_aliases` by
    (rpt strip_tac >> fs[] >>
     qpat_x_assum `!v. protected v ==> _` drule >> strip_tac >>
     `copy_row_unique_dalloca live v` by
       (qexists_tac `i` >> simp[] >> metis_tac[ssa_unique_output]) >>
     metis_tac[copy_row_alias_excludes_dalloca]) >>
  `carry ==> ~retpc_var origin src_root /\ MEM src_root (fn_ir_vars origin) /\
        !v. v IN dst_aliases ==> ~retpc_var origin v` by
    (strip_tac >> fs[] >>
     drule_all_then strip_assume_tac copy_row_ircf_rewrite_no_retpc >>
     drule dfg_build_function_correct >> strip_tac >>
     `MEM src_root (fn_ir_vars live)` by
       (fs[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block]) >>
     metis_tac[]) >>
  simp[LIST_REL_EL_EQN, EL_MAPi] >> rpt gen_tac >> disch_tac >>
  Cases_on `n = k`
  >- (simp[mk_nop_inst_def, get_successors_def, is_terminator_def] >>
      strip_tac >> fs[EVERY_MEM] >> metis_tac[EL_MEM]) >>
  simp[] >> IF_CASES_TAC >> simp[ircf_copy_row_successors] >>
  conj_tac
  >- (strip_tac >> conj_tac
      >- (simp[LIST_REL_EL_EQN, EL_MAP] >> gen_tac >> rename1 `pos < _ ==> _` >> strip_tac >>
          Cases_on `EL pos (EL n bb.bb_instructions).inst_operands` >> simp[] >>
          IF_CASES_TAC >> simp[] >> metis_tac[]) >>
      strip_tac >>
      `MEM (EL n bb.bb_instructions) (fn_insts live)` by metis_tac[MEM_fn_insts, EL_MEM] >>
      qpat_x_assum `MEM (EL n _).inst_id (MAP _ _)`
        (strip_assume_tac o SIMP_RULE (srw_ss())
          [MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD, PULL_EXISTS]) >>
      rename1 `MEM (v,ri,pos) (icf_alias_use_positions _ _)` >>
      `MEM ri (fn_insts live)` by
        (drule icf_collect_aliases_ircf_alias >> strip_tac >>
         gvs[ircf_alias_use_positions_mem]) >>
      `ri = EL n bb.bb_instructions` by metis_tac[fn_inst_ids_distinct_inj] >>
      qpat_x_assum `!v inst pos. _` (qspecl_then [`v`, `ri`, `pos`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> qpat_x_assum `ri = _` SUBST_ALL_TAC >> fs[]) >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  simp[MAP_EQ_CONS, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality ricf_copy_row_operands:
  ricf_event_ok edit bb /\
  edit.rfe_ctx.icf_dfg = dfg_build_function live /\
  fn_inst_ids_distinct live /\ MEM bb live.fn_blocks /\
  copy_row_shape_live live /\
  (carry ==> ssa_form live /\ copy_row_cert_live origin live) /\
  n < LENGTH bb.bb_instructions /\ n <> edit.rfe_index ==>
  LIST_REL (copy_walk_operand origin carry) (EL n bb.bb_instructions).inst_operands
    (EL n (ricf_event_apply edit bb).bb_instructions).inst_operands
Proof
  strip_tac >>
  drule_all_then assume_tac ricf_event_operand_length >>
  `(!l. ricf_event_source edit bb <> Label l) /\
    (carry ==> !v. ricf_event_source edit bb = Var v ==>
         MEM v (fn_ir_vars origin) /\ ~retpc_var origin v)` by
    (mp_tac (SPEC_ALL ricf_copy_row_no_opaque_source) >>
     impl_tac >- (fs[] >> metis_tac[]) >>
     fs[] >> metis_tac[]) >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> strip_tac >>
  drule_all_then SUBST1_TAC ricf_event_operand >>
  IF_CASES_TAC >> simp[] >>
  qpat_x_assum `MEM (_,_) (MAP _ _)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP, pairTheory.EXISTS_PROD]) >>
  rename1 `MEM (ri,pos) edit.rfe_sites` >>
  drule_all_then strip_assume_tac ricf_copy_row_site_alias >>
  `MEM (EL n bb.bb_instructions) (fn_insts live)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `ri = EL n bb.bb_instructions` by metis_tac[fn_inst_ids_distinct_inj] >>
  `carry ==> ~retpc_var live v` by
    (strip_tac >> fs[] >> metis_tac[copy_row_alloca_no_retpc, copy_row_alias_retpc]) >>
  gvs[] >> metis_tac[]
QED

Triviality ricf_copy_row_step:
  ricf_event_ok edit bb /\
  edit.rfe_ctx.icf_dfg = dfg_build_function live /\
  fn_inst_ids_distinct live /\ MEM bb live.fn_blocks /\
  (shaped ==> copy_row_shape_live live) /\
  (carry ==> ssa_form live /\ copy_row_cert_live origin live) /\
  (shaped ==> copy_row_mcopy_outputs bb.bb_instructions) ==>
  LIST_REL (copy_row_inst_edit origin shaped carry protected) bb.bb_instructions
    (ricf_event_apply edit bb).bb_instructions
Proof
  strip_tac >>
  drule_then strip_assume_tac ricf_event_copy_shape >>
  `ricf_block_edit bb (ricf_event_apply edit bb)` by
    (irule ricf_event_block_edit >> simp[] >> rpt strip_tac >>
     drule_all_then strip_assume_tac ricf_event_sites_function >>
     `MEM (EL i bb.bb_instructions) (fn_insts live)`
       by metis_tac[MEM_fn_insts, EL_MEM] >>
     metis_tac[fn_inst_ids_distinct_inj]) >>
  fs[ricf_block_edit_def, LIST_REL_EL_EQN] >>
  rpt gen_tac >> disch_tac >>
  `n < LENGTH bb.bb_instructions` by simp[] >>
  qpat_x_assum `LENGTH bb.bb_instructions = _` kall_tac >>
  Cases_on `n = edit.rfe_index`
  >- (gvs[ricf_event_copy_def] >>
      `shaped ==> (EL edit.rfe_index bb.bb_instructions).inst_outputs = []` by
        (fs[EVERY_MEM] >> simp[EL_MEM]) >>
      simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi, mk_nop_inst_def,
           get_successors_def, is_terminator_def]) >>
  `(EL n (ricf_event_apply edit bb).bb_instructions).inst_opcode =
      (EL n bb.bb_instructions).inst_opcode` by
    (simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
     IF_CASES_TAC >> simp[]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[ricf_inst_edit_def] >> strip_tac >>
  `shaped ==>
    LIST_REL (copy_walk_operand origin carry) (EL n bb.bb_instructions).inst_operands
      (EL n (ricf_event_apply edit bb).bb_instructions).inst_operands` by
    (strip_tac >>
     `copy_row_shape_live live` by metis_tac[] >>
     drule_all_then ACCEPT_TAC (BETA_RULE ricf_copy_row_operands)) >>
  `(EL n (ricf_event_apply edit bb).bb_instructions).inst_outputs =
      (EL n bb.bb_instructions).inst_outputs /\
    (EL n (ricf_event_apply edit bb).bb_instructions).inst_error_msg =
      (EL n bb.bb_instructions).inst_error_msg /\
    (EL n (ricf_event_apply edit bb).bb_instructions).inst_alloc_pin =
      (EL n bb.bb_instructions).inst_alloc_pin` by
    (simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
     IF_CASES_TAC >> simp[]) >>
  Cases_on `(EL n bb.bb_instructions).inst_opcode = INVOKE`
  >- fs[LIST_REL_EL_EQN, get_successors_def, is_terminator_def] >>
  `EL n (ricf_event_apply edit bb).bb_instructions = EL n bb.bb_instructions`
    by metis_tac[] >>
  simp[]
QED

Overload copy_row_live[local] = ``
  \origin shaped carry protected extra (live:ir_function) ctx.
    ctx.icf_dfg = dfg_build_function live /\ fn_inst_ids_distinct live /\ wf_function live /\
    (shaped ==> copy_row_shape_live live /\ extra live ctx) /\
    (carry ==>
      shaped /\ ssa_form live /\ copy_row_cert_live origin live /\
      ctx.icf_multi_defined = {} /\
      (all_reachable live ==> def_dominates_uses live) /\
      (!v. protected v ==>
        ?i. MEM i (fn_insts live) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs))``

Triviality copy_row_edit_inst_shape:
  copy_row_inst_edit origin T carry protected i j /\
  inst_wf i /\ i.inst_opcode <> DRET /\ inst_shape_ok_at ShapeO2 i ==>
  inst_wf j /\ j.inst_opcode <> DRET /\ inst_shape_ok_at ShapeO2 j
Proof
  strip_tac >> Cases_on `j.inst_opcode = i.inst_opcode`
  >- (
    `j = i with inst_operands := j.inst_operands` by
      fs[instruction_component_equality] >>
    conj_tac
    >- (mp_tac (Q.INST [`ops` |-> `j.inst_operands`, `src` |-> `origin`] copy_walk_inst_wf) >>
        impl_tac >- (BETA_TAC >> fs[] >> metis_tac[]) >>
        metis_tac[]) >>
    simp[] >>
    `MAP get_label j.inst_operands = MAP get_label i.inst_operands` by
      metis_tac[BETA_RULE copy_walk_operand_list_labels] >>
    `i.inst_opcode = OFFSET ==> j.inst_operands = i.inst_operands` by
      (strip_tac >>
       `!v. ~MEM (Var v) i.inst_operands` by
         (fs[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
          namedCases_on `i.inst_operands` ["", "a rest"] >> gvs[] >>
          Cases_on `a` >> gvs[] >>
          namedCases_on `rest` ["", "b tail"] >> gvs[] >>
          Cases_on `b` >> Cases_on `tail` >> gvs[]) >>
       fs[] >> drule_all_then ACCEPT_TAC (BETA_RULE copy_walk_operand_list_fixed)) >>
    mp_tac (Q.INST [`xs` |-> `j.inst_operands`, `inst` |-> `i`,
                    `sh` |-> `ShapeO2`] inst_shape_ok_at_operand_projection) >>
    impl_tac >- (simp[] >> metis_tac[]) >> metis_tac[]) >>
  gvs[mk_nop_inst_def, inst_wf_def, opcode_case_def, inst_shape_ok_at_def,
      is_read0_opcode_def] >>
  simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def]
QED

Triviality copy_row_edit_shape_live:
  LIST_REL (copy_row_inst_edit origin T carry protected) (fn_insts f) (fn_insts g) /\
  copy_row_shape_live f ==> copy_row_shape_live g
Proof
  simp[fn_inst_wf_def, no_dret_def, EVERY_MEM, GSYM PULL_EXISTS, GSYM fn_insts_MEM] >>
  strip_tac >>
  `!j. MEM j (fn_insts g) ==>
       inst_wf j /\ j.inst_opcode <> DRET /\ inst_shape_ok_at ShapeO2 j` by
    (gen_tac >> strip_tac >> drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     mp_tac (Q.INST [`i` |-> `x`] copy_row_edit_inst_shape) >>
     impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
                  metis_tac[fn_insts_mem_block]) >>
     simp[]) >>
  rpt conj_tac
  >- metis_tac[MEM_fn_insts]
  >- metis_tac[]
  >- metis_tac[] >>
  simp[] >> rpt strip_tac >>
  rename1 `MEM j (fn_insts g)` >>
  `inst_wf j` by metis_tac[] >>
  qpat_x_assum `inst_wf j` mp_tac >>
  asm_rewrite_tac[inst_wf_def, opcode_case_def] >> simp[]
QED

Triviality copy_walk_retpc_mem:
  !xs ys. LIST_REL (copy_walk_operand origin T) xs ys /\ retpc_var origin v ==>
    (MEM (Var v) ys <=> MEM (Var v) xs)
Proof
  Induct >- simp[] >> Cases_on `ys` >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Overload copy_walk_chain_writer[local] = ``
  \origin i. i.inst_opcode = RETPC_PARAM \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
     ?v. retpc_var origin v /\ MEM (Var v) i.inst_operands)``

Triviality copy_row_edit_retpc_chain:
  copy_row_inst_edit origin T T protected i j /\ inst_wf i /\
  (copy_walk_chain_writer origin i \/ copy_walk_chain_writer origin j) ==>
  j = i
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `j.inst_opcode = i.inst_opcode`
  >- (
    fs[] >>
    `!v. retpc_var origin v ==>
          (MEM (Var v) j.inst_operands <=> MEM (Var v) i.inst_operands)` by
      metis_tac[SIMP_RULE (srw_ss()) [] copy_walk_retpc_mem] >>
    `i.inst_opcode = RETPC_PARAM \/
      i.inst_opcode = PHI \/
      (i.inst_opcode = ASSIGN /\ ?v. retpc_var origin v /\ MEM (Var v) i.inst_operands)` by
      metis_tac[] >>
    pop_assum strip_assume_tac >> fs[instruction_component_equality] >>
    qpat_x_assum `inst_wf i` mp_tac >>
    asm_rewrite_tac[inst_wf_def, opcode_case_def] >>
    simp[LENGTH_EQ_NUM_compute] >> rpt strip_tac >> fs[]
    >- (Cases_on `h` >> gvs[operand_lit_value_def]) >>
    gvs[]) >>
  gvs[]
QED

Triviality copy_row_edit_var_provenance:
  LIST_REL (copy_row_inst_edit origin T T protected) (fn_insts f) (fn_insts g) /\
  (!v. MEM v (fn_ir_vars f) ==> MEM v (fn_ir_vars origin)) /\ MEM v (fn_ir_vars g) ==>
  MEM v (fn_ir_vars origin)
Proof
  simp[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
  strip_tac >>
  `MEM inst (fn_insts g)` by metis_tac[MEM_fn_insts] >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  `?bb. MEM bb f.fn_blocks /\ MEM x bb.bb_instructions` by metis_tac[fn_insts_mem_block] >>
  RULE_ASSUM_TAC BETA_RULE >> Cases_on `inst.inst_opcode = x.inst_opcode` >>
  fs[mk_nop_inst_def] >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  metis_tac[]
QED

Triviality copy_walk_retpc_last:
  LIST_REL (copy_walk_operand origin T) (front ++ [Var v]) ys /\ retpc_var origin v ==>
  ?prefix. ys = prefix ++ [Var v] /\ LIST_REL (copy_walk_operand origin T) front prefix
Proof
  simp[GSYM SNOC_APPEND, LIST_REL_SNOC] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality copy_row_edit_opaque:
  copy_row_inst_edit origin T T protected i j /\
  (!v. retpc_var origin v /\ MEM (Var v) i.inst_operands ==> retpc_use_ok i v) /\
  retpc_var origin v /\ MEM (Var v) j.inst_operands ==> retpc_use_ok j v
Proof
  strip_tac >> Cases_on `j.inst_opcode = i.inst_opcode` >> gvs[mk_nop_inst_def] >>
  `MEM (Var v) i.inst_operands` by
    metis_tac[SIMP_RULE (srw_ss()) [] copy_walk_retpc_mem] >>
  `retpc_use_ok i v` by metis_tac[] >>
  fs[retpc_use_ok_def] >> gvs[] >>
  drule_all_then strip_assume_tac (SIMP_RULE (srw_ss()) [] copy_walk_retpc_last) >>
  gvs[] >> metis_tac[SIMP_RULE (srw_ss()) [] copy_walk_retpc_mem]
QED

Triviality copy_row_edit_cert_live:
  LIST_REL (copy_row_inst_edit origin T T protected) (fn_insts f) (fn_insts g) /\
  copy_row_shape_live f /\ copy_row_cert_live origin f ==>
  copy_row_cert_live origin g
Proof
  strip_tac >>
  `!i. copy_walk_chain_writer origin i ==>
       (MEM i (fn_insts g) <=> MEM i (fn_insts f))` by
    (gen_tac >> disch_tac >> eq_tac >> strip_tac
     >- (drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
         `inst_wf x` by metis_tac[fn_insts_mem_block, fn_inst_wf_def] >>
         mp_tac (Q.INST [`i` |-> `x`, `j` |-> `i`] copy_row_edit_retpc_chain) >>
         impl_tac
         >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
             conj_tac >- first_assum ACCEPT_TAC >>
             conj_tac >- first_assum ACCEPT_TAC >> disj2_tac >> first_assum ACCEPT_TAC) >>
         simp[]) >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP >>
     `inst_wf i` by metis_tac[fn_insts_mem_block, fn_inst_wf_def] >>
     mp_tac (Q.INST [`j` |-> `y`] copy_row_edit_retpc_chain) >>
     impl_tac
     >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >> disj1_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >> gvs[]) >>
  `!v. retpc_var g v <=> retpc_var origin v` by
   (`!v. retpc_var g v <=> retpc_var f v` suffices_by metis_tac[] >>
    irule retpc_chain_writers_unchanged >> fs[] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (simp[opaque_use_ok_def] >> rpt strip_tac >>
      drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
      rename1 `MEM old (fn_insts f)` >> rename1 `retpc_use_ok inst v` >>
      `!w. retpc_var origin w /\ MEM (Var w) old.inst_operands ==> retpc_use_ok old w` by
        metis_tac[opaque_use_ok_retpc_use] >>
      mp_tac (Q.INST [`i` |-> `old`, `j` |-> `inst`] copy_row_edit_opaque) >>
      impl_tac
      >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
          conj_tac >- first_assum ACCEPT_TAC >> asm_simp_tac bool_ss []) >>
      disch_then ACCEPT_TAC) >>
  gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL copy_row_edit_var_provenance) >>
  impl_tac
  >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
      conj_tac >- first_assum ACCEPT_TAC >> asm_simp_tac bool_ss []) >>
  disch_then ACCEPT_TAC
QED

Triviality copy_row_live_next:
  copy_row_live origin shaped carry protected extra f ctx /\ copy_row_fn_edit origin shaped carry protected f g /\
  next.icf_dfg = dfg_build_function g /\ next.icf_multi_defined = ctx.icf_multi_defined /\
  (carry /\ all_reachable g ==> def_dominates_uses g) /\
  (shaped ==> extra g next) ==>
  copy_row_live origin shaped carry protected extra g next
Proof
  BETA_TAC >> strip_tac >>
  `MAP (\i. i.inst_id) (fn_insts g) = MAP (\i. i.inst_id) (fn_insts f)` by
    (mp_tac (Q.INST [`xs` |-> `fn_insts f`, `ys` |-> `fn_insts g`] copy_row_edit_ids) >>
     BETA_TAC >> asm_simp_tac bool_ss []) >>
  `fn_inst_ids_distinct g` by fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  `wf_function g` by
    (mp_tac (SPEC_ALL copy_row_edit_wf) >> BETA_TAC >> asm_simp_tac bool_ss []) >>
  simp[] >> conj_tac
  >- (strip_tac >> fs[] >>
      drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] copy_row_edit_shape_live)) >>
  strip_tac >> Cases_on `shaped` >> Cases_on `carry` >> gvs[] >>
  drule_then assume_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`carry` |-> `T`] copy_row_edit_outputs)) >>
  fs[ssa_form_def] >>
  `copy_row_cert_live origin g` by
    (mp_tac (SIMP_RULE (srw_ss()) [] (SPEC_ALL copy_row_edit_cert_live)) >> fs[]) >>
  fs[] >> rpt strip_tac >> res_tac >>
  metis_tac[SIMP_RULE (srw_ss()) [] copy_row_edit_dalloca]
QED

Overload copy_row_edit_step[local] = ``
  \edit f pre post acc k.
    OPTION_BIND acc (\(changed,ctx,bb).
      if k >= LENGTH bb.bb_instructions then SOME (changed,ctx,bb)
      else if (EL k bb.bb_instructions).inst_opcode <> MCOPY then SOME (changed,ctx,bb)
      else
        case edit ctx (f with fn_blocks := pre ++ [bb] ++ post) bb k of
          NONE => NONE
        | SOME NONE => SOME (changed,ctx,bb)
        | SOME (SOME xs) =>
            let next = bb with bb_instructions := xs in
            SOME (T,ctx with icf_dfg := dfg_build_function
                    (f with fn_blocks := pre ++ [next] ++ post),next))``

Overload copy_row_edit_ok[local] = ``
  \origin shaped carry protected extra edit.
    !ctx live bb k xs.
      copy_row_live origin shaped carry protected extra live ctx /\ MEM bb live.fn_blocks /\
      edit ctx live bb k = SOME (SOME xs) ==>
      LIST_REL (copy_row_inst_edit origin shaped carry protected) bb.bb_instructions xs /\
      (carry /\ all_reachable live ==> copy_row_block_uses live bb xs)``

(* The supplier can carry an invariant through the same successful edits as
   the SSA walk. The callback gets the geometry and ordered outputs. *)
Overload copy_row_extra_on[local] = ``
  \extra edited.
    !ctx live pre bb post k xs.
      wf_function live /\ fn_inst_wf live /\
      ctx.icf_dfg = dfg_build_function live /\
      live.fn_blocks = pre ++ [bb] ++ post /\ extra live ctx /\
      edited ctx live bb k xs /\
      copy_row_cfg (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post) = copy_row_cfg live /\
      MAP (\i. i.inst_outputs) (fn_insts (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post)) = MAP (\i. i.inst_outputs) (fn_insts live) ==>
      extra (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post) (ctx with icf_dfg := dfg_build_function (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post))``

Overload copy_row_extra_ok[local] = ``
  \extra edit. copy_row_extra_on extra
    (\ctx live bb k xs. edit ctx live bb k = SOME (SOME xs))``

Overload ircf_copy_row_extra_ok[local] = ``
  \extra. copy_row_extra_on extra
    (\ctx live bb k xs. ircf_try_forward ctx bb k = SOME xs)``

Triviality copy_row_step_live:
  (shaped ==> copy_row_extra_ok extra edit) /\
  copy_row_edit_ok origin shaped carry protected extra edit /\
  copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [bb] ++ post) ctx /\
  copy_row_edit_step edit f pre post (SOME (c,ctx,bb)) k = SOME (c',ctx',bb') ==>
  copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [bb'] ++ post) ctx' /\
  copy_row_fn_edit origin shaped carry protected (f with fn_blocks := pre ++ [bb] ++ post)
    (f with fn_blocks := pre ++ [bb'] ++ post)
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `copy_row_edit_step _ _ _ _ _ _ = _` mp_tac >>
  simp[LET_THM, pairTheory.UNCURRY] >>
  IF_CASES_TAC >- (simp[] >> strip_tac >> gvs[LIST_REL_refl]) >>
  IF_CASES_TAC >- (simp[] >> strip_tac >> gvs[LIST_REL_refl]) >>
  Cases_on `edit ctx (f with fn_blocks := pre ++ [bb] ++ post) bb k` >- simp[] >>
  rename1 `edit _ _ _ _ = SOME result` >>
  Cases_on `result`
  >- (simp[] >> strip_tac >> gvs[LIST_REL_refl]) >>
  simp[] >> strip_tac >> gvs[] >>
  qabbrev_tac `live = f with fn_blocks := pre ++ [bb] ++ post` >>
  `MEM bb live.fn_blocks` by simp[Abbr `live`] >>
  qpat_x_assum `!ctx live bb k xs. _`
    (qspecl_then [`ctx`, `live`, `bb`, `k`, `x`] mp_tac) >>
  simp_tac bool_ss [] >> impl_tac >- simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `copy_row_fn_edit origin shaped carry protected live
      (f with fn_blocks := pre ++ [bb with bb_instructions := x] ++ post)` by
    (mp_tac (Q.INST [`next` |-> `bb with bb_instructions := x`] copy_row_block_edit) >>
     fs[Abbr `live`]) >>
  conj_tac
  >- (qabbrev_tac `updated = f with fn_blocks := pre ++ [bb with bb_instructions := x] ++ post` >>
      `carry /\ all_reachable updated ==> def_dominates_uses updated` by
        (strip_tac >>
         `all_reachable live` by metis_tac[copy_row_same_cfg_reachable] >>
         mp_tac (Q.INST [`f` |-> `live`, `g` |-> `updated`, `xs` |-> `x`, `origin` |-> `origin`]
           copy_row_update_dominance) >> gvs[Abbr `live`, Abbr `updated`]) >>
      `shaped ==> extra updated (ctx with icf_dfg := dfg_build_function updated)` by
        (strip_tac >>
         `MAP (\i. i.inst_outputs) (fn_insts updated) =
            MAP (\i. i.inst_outputs) (fn_insts live)` by
           (mp_tac (Q.INST [`xs` |-> `fn_insts live`, `ys` |-> `fn_insts updated`]
               copy_row_edit_outputs) >> fs[Abbr `updated`]) >>
         qpat_x_assum `shaped ==> !a b c d e f g. _` (fn th =>
           qspecl_then [`ctx`, `live`, `pre`, `bb`, `post`, `k`, `x`]
             mp_tac (MATCH_MP th (ASSUME ``shaped:bool``))) >>
         fs[Abbr `live`, Abbr `updated`]) >>
      mp_tac (Q.INST [`f` |-> `live`, `g` |-> `updated`,
        `next` |-> `ctx with icf_dfg := dfg_build_function updated`] copy_row_live_next) >>
      simp[] >> metis_tac[]) >>
  fs[Abbr `live`]
QED

Triviality copy_row_fold_failure:
  !ks. FOLDL (copy_row_edit_step edit f pre post) NONE ks = NONE
Proof
  Induct >> asm_simp_tac bool_ss [FOLDL, OPTION_BIND_def]
QED

Triviality copy_row_block_fold:
  !ks c ctx bb c' ctx' bb'.
    (shaped ==> copy_row_extra_ok extra edit) /\
    copy_row_edit_ok origin shaped carry protected extra edit /\
    copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [bb] ++ post) ctx /\
    FOLDL (copy_row_edit_step edit f pre post) (SOME (c,ctx,bb)) ks = SOME (c',ctx',bb') ==>
    copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [bb'] ++ post) ctx' /\
    copy_row_fn_edit origin shaped carry protected (f with fn_blocks := pre ++ [bb] ++ post)
      (f with fn_blocks := pre ++ [bb'] ++ post)
Proof
  Induct >- simp[LIST_REL_refl] >>
  pure_rewrite_tac[FOLDL] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `copy_row_edit_step edit f pre post (SOME (c,ctx,bb)) h` >-
    (qpat_x_assum `FOLDL _ _ ks = _` mp_tac >>
     BETA_TAC >> asm_simp_tac bool_ss [copy_row_fold_failure, NOT_NONE_SOME]) >>
  rename1 `copy_row_edit_step _ _ _ _ _ _ = SOME result` >> PairCases_on `result` >>
  rename1 `copy_row_edit_step _ _ _ _ _ _ = SOME (changed,mid_ctx,mid)` >>
  qpat_assum `copy_row_edit_step _ _ _ _ _ _ = SOME (changed,mid_ctx,mid)` (fn edit_result =>
    qpat_x_assum `FOLDL _ _ ks = _` (assume_tac o REWRITE_RULE [edit_result] o BETA_RULE)) >>
  `copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [mid] ++ post) mid_ctx /\
    copy_row_fn_edit origin shaped carry protected (f with fn_blocks := pre ++ [bb] ++ post)
      (f with fn_blocks := pre ++ [mid] ++ post)` by
    (mp_tac (Q.INST [`c'` |-> `changed`, `ctx'` |-> `mid_ctx`, `bb'` |-> `mid`,
                    `k` |-> `h`] copy_row_step_live) >>
     impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     BETA_TAC >> disch_then ACCEPT_TAC) >>
  first_x_assum (qspecl_then [`changed`, `mid_ctx`, `mid`, `c'`, `ctx'`, `bb'`] mp_tac) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> strip_tac >> conj_tac >- simp[] >>
  mp_tac (Q.INST [`f` |-> `f with fn_blocks := pre ++ [bb] ++ post`,
                  `g` |-> `f with fn_blocks := pre ++ [mid] ++ post`,
                  `h` |-> `f with fn_blocks := pre ++ [bb'] ++ post`]
        copy_row_fn_edit_trans) >> BETA_TAC >> asm_simp_tac bool_ss []
QED

Overload copy_row_visit_block[local] = ``
  \edit ctx f pre post bb.
    FOLDL (copy_row_edit_step edit f pre post) (SOME (F,ctx,bb))
      (COUNT_LIST (LENGTH bb.bb_instructions))``

Overload copy_row_visit_fn[local] = ``
  \visit f.
    FOLDL (\acc k. OPTION_BIND acc (\(changed,ctx,pre).
      OPTION_MAP (\(c,next,bb). (changed \/ c,next,pre ++ [bb]))
        (visit ctx f pre (DROP (k + 1) f.fn_blocks) (EL k f.fn_blocks))))``

Overload copy_row_visit_ok[local] = ``
  \origin shaped carry protected extra visit f.
    !ctx pre post bb c next bb'.
      copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [bb] ++ post) ctx /\
      visit ctx f pre post bb = SOME (c,next,bb') ==>
      copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ [bb'] ++ post) next /\
      copy_row_fn_edit origin shaped carry protected (f with fn_blocks := pre ++ [bb] ++ post)
        (f with fn_blocks := pre ++ [bb'] ++ post)``

Triviality copy_row_fn_fold:
  !n changed ctx pre.
    copy_row_visit_ok origin shaped carry protected extra visit f /\
    copy_row_live origin shaped carry protected extra f init /\ n <= LENGTH f.fn_blocks /\
    copy_row_visit_fn visit f (SOME (F,init,[])) (COUNT_LIST n) = SOME (changed,ctx,pre) ==>
    copy_row_live origin shaped carry protected extra (f with fn_blocks := pre ++ DROP n f.fn_blocks) ctx /\
    copy_row_fn_edit origin shaped carry protected f (f with fn_blocks := pre ++ DROP n f.fn_blocks)
Proof
  Induct
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_x_assum `copy_row_visit_fn _ _ _ _ = _` mp_tac >>
      simp_tac bool_ss [COUNT_LIST_SNOC, FOLDL, SOME_11, pairTheory.PAIR_EQ] >>
      strip_tac >>
      qpat_x_assum `[] = pre` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `init = ctx` (SUBST_ALL_TAC o SYM) >>
      simp_tac (srw_ss()) [LIST_REL_refl] >>
      BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[COUNT_LIST_SNOC, FOLDL_SNOC] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `copy_row_visit_fn visit f (SOME (F,init,[])) (COUNT_LIST n)` >- fs[] >>
  rename1 `copy_row_visit_fn _ _ _ _ = SOME prefix` >> PairCases_on `prefix` >>
  rename1 `copy_row_visit_fn _ _ _ _ = SOME (old_changed,old_ctx,old_pre)` >>
  `n < LENGTH f.fn_blocks /\ n <= LENGTH f.fn_blocks` by decide_tac >>
  first_x_assum (qspecl_then [`old_changed`, `old_ctx`, `old_pre`] mp_tac) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >>
               (REFL_TAC ORELSE first_assum ACCEPT_TAC)) >>
  drule_then (fn th => PURE_ONCE_REWRITE_TAC [th]) DROP_EL_CONS >>
  strip_tac >>
  Cases_on `visit old_ctx f old_pre (DROP (n + 1) f.fn_blocks) (EL n f.fn_blocks)` >- fs[] >>
  rename1 `visit _ _ _ _ _ = SOME result` >> PairCases_on `result` >>
  rename1 `visit _ _ _ _ _ = SOME (mark,next,bb)` >>
  qpat_assum `visit old_ctx f old_pre _ _ = _` (fn step =>
    qpat_x_assum `_ = SOME (changed,ctx,pre)`
      (strip_assume_tac o SIMP_RULE bool_ss [OPTION_BIND_def, OPTION_MAP_DEF,
        SOME_11, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ, step])) >>
  qpat_x_assum `!ctx pre post bb c next bb'. _`
    (qspecl_then [`old_ctx`, `old_pre`, `DROP (n + 1) f.fn_blocks`, `EL n f.fn_blocks`,
                  `mark`, `next`, `bb`] mp_tac) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND, arithmeticTheory.ADD1] >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `old_pre ++ [bb] = pre` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `next = ctx` (SUBST_ALL_TAC o SYM) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [
    `g` |-> `f with fn_blocks := old_pre ++ EL n f.fn_blocks :: DROP (n + 1) f.fn_blocks`,
    `h` |-> `f with fn_blocks := old_pre ++ bb :: DROP (n + 1) f.fn_blocks`]
      copy_row_fn_edit_trans) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality copy_row_visit_ok_from_edit:
  (shaped ==> copy_row_extra_ok extra edit) /\ copy_row_edit_ok origin shaped carry protected extra edit ==>
  copy_row_visit_ok origin shaped carry protected extra (copy_row_visit_block edit) f
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`COUNT_LIST (LENGTH bb.bb_instructions)`, `F`, `ctx`, `bb`,
        `c`, `next`, `bb'`] copy_row_block_fold) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> disch_then ACCEPT_TAC
QED

Overload ircf_copy_row_edit[local] = ``\ctx live bb k. SOME (ircf_try_forward ctx bb k)``

Overload ricf_copy_row_edit[local] = ``
  \rule ctx live bb k.
    OPTION_MAP (OPTION_MAP (\(src,sites).
      ricf_apply_forward bb.bb_instructions k
        (case src of SOME v => Var v | NONE => EL 1 (EL k bb.bb_instructions).inst_operands)
        sites))
      (ricf_try_forward rule ctx live bb k)``

Triviality ircf_copy_row_edit_ok:
  copy_row_edit_ok origin shaped carry protected extra ircf_copy_row_edit
Proof
  simp[] >> rpt gen_tac >> strip_tac >>
  `shaped ==> copy_row_mcopy_outputs bb.bb_instructions` by
    (strip_tac >> fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  mp_tac (SIMP_RULE (srw_ss()) [] ircf_copy_row_step) >>
  simp[] >> strip_tac >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`f` |-> `live`] ircf_copy_row_uses) >> simp[wf_ssa_def]
QED

Triviality ricf_copy_row_edit_ok:
  copy_row_edit_ok origin shaped carry protected extra (ricf_copy_row_edit rule)
Proof
  simp[AllCaseEqs(), PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME result)` >>
  PairCases_on `result` >> fs[] >>
  `shaped ==> copy_row_mcopy_outputs bb.bb_instructions` by
    (strip_tac >> fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  qabbrev_tac `e = <|rfe_ctx := ctx; rfe_rule := rule; rfe_live_fn := live;
           rfe_index := k; rfe_source := result0; rfe_sites := result1|>` >>
  `ricf_event_ok e bb /\ e.rfe_ctx = ctx` by simp[Abbr `e`, ricf_event_ok_def] >>
  `(ricf_event_apply e bb).bb_instructions =
       ricf_apply_forward bb.bb_instructions k
         (case result0 of NONE => EL 1 (EL k bb.bb_instructions).inst_operands | SOME v => Var v) result1` by
    simp[Abbr `e`, ricf_event_apply_def, ricf_event_source_def] >>
  mp_tac (Q.INST [`edit` |-> `e`] ricf_copy_row_step) >>
  simp[PULL_EXISTS] >> strip_tac >> simp[PULL_EXISTS] >>
  strip_tac >> gvs[PULL_EXISTS] >>
  mp_tac (Q.INST [`edit` |-> `e`, `f` |-> `live`] ricf_copy_row_uses) >>
  simp[wf_ssa_def, PULL_EXISTS]
QED

Triviality copy_row_visit_all:
  copy_row_visit_ok origin shaped carry protected extra visit f /\ copy_row_live origin shaped carry protected extra f init /\
  copy_row_visit_fn visit f (SOME (F,init,[])) (COUNT_LIST (LENGTH f.fn_blocks)) =
    SOME (changed,ctx,bbs) ==>
  copy_row_live origin shaped carry protected extra (f with fn_blocks := bbs) ctx /\
  copy_row_fn_edit origin shaped carry protected f (f with fn_blocks := bbs)
Proof
  mp_tac (Q.SPECL [`LENGTH f.fn_blocks`, `changed`, `ctx`, `bbs`] copy_row_fn_fold) >>
  REWRITE_TAC [DROP_LENGTH_NIL, APPEND_NIL, arithmeticTheory.LESS_EQ_REFL]
QED

Triviality copy_row_total_fold:
  !ks start (advance : 'a -> 'b -> 'a).
    FOLDL (\acc k. OPTION_BIND acc (\state. SOME (advance state k))) (SOME start) ks =
    SOME (FOLDL advance start ks)
Proof
  Induct >> simp[]
QED

Triviality ircf_copy_row_visit:
  copy_row_visit_block ircf_copy_row_edit ctx f pre post bb =
    SOME (ircf_transform_block ctx f pre post bb)
Proof
  simp_tac bool_ss [ircf_transform_block_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `SOME (FOLDL advance (F,ctx,bb) _)` >>
  qmatch_goalsub_abbrev_tac `FOLDL row_advance (SOME (F,ctx,bb)) _` >>
  `row_advance = (\acc k. OPTION_BIND acc (\state. SOME (advance state k)))` suffices_by
    (disch_then SUBST1_TAC >> MATCH_ACCEPT_TAC copy_row_total_fold) >>
  simp[FUN_EQ_THM, FORALL_OPTION, FORALL_PROD, Abbr `advance`, Abbr `row_advance`] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  qmatch_goalsub_rename_tac `ircf_try_forward live_ctx cur_bb k` >>
  Cases_on `ircf_try_forward live_ctx cur_bb k` >> simp[]
QED

Triviality ricf_copy_row_visit:
  ricf_pass_block rule = copy_row_visit_block (ricf_copy_row_edit rule)
Proof
  simp[FUN_EQ_THM, ricf_pass_block_def, LET_THM] >> rpt gen_tac >>
  AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, FORALL_OPTION, FORALL_PROD] >> rpt strip_tac >>
  qmatch_goalsub_rename_tac `ricf_try_forward rule live_ctx _ cur_bb k` >>
  Cases_on `ricf_try_forward rule live_ctx (f with fn_blocks := pre ++ [cur_bb] ++ post)
    cur_bb k` >> simp[] >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME attempt` >>
  Cases_on `attempt` >> simp[] >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME edit)` >>
  PairCases_on `edit` >> simp[]
QED

Triviality copy_row_visit_edit_result:
  (shaped ==> copy_row_extra_ok extra edit) /\ copy_row_edit_ok origin shaped carry protected extra edit /\ copy_row_live origin shaped carry protected extra f init /\
  copy_row_visit_fn (copy_row_visit_block edit) f (SOME (F,init,[])) (COUNT_LIST (LENGTH f.fn_blocks)) =
    SOME (changed,ctx,bbs) ==>
  copy_row_live origin shaped carry protected extra (f with fn_blocks := bbs) ctx /\
  copy_row_fn_edit origin shaped carry protected f (f with fn_blocks := bbs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`visit` |-> `copy_row_visit_block edit`] copy_row_visit_all) >>
  impl_tac
  >- (conj_tac >- (mp_tac copy_row_visit_ok_from_edit >> BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
                   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
      BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> disch_then ACCEPT_TAC
QED

Triviality copy_row_live_result:
  copy_row_live origin shaped carry protected extra g ctx /\ copy_row_fn_edit origin shaped carry protected f g ==>
  copy_row_fn_edit origin shaped carry protected f g /\
  (carry /\ all_reachable f ==> wf_ssa g) /\
  (?ctx. copy_row_live origin shaped carry protected extra g ctx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
    simp[wf_ssa_def] >> strip_tac >>
    `all_reachable g` by metis_tac[copy_row_same_cfg_reachable] >> fs[]) >>
  qexists_tac `ctx` >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality ircf_copy_row_fn_edit:
  (shaped ==> copy_row_extra_ok extra ircf_copy_row_edit) /\
  copy_row_live origin shaped carry protected extra f (icf_build_ctx meta fns rma f) ==>
  copy_row_fn_edit origin shaped carry protected f (ircf_transform_function meta fns rma f) /\
  (carry /\ all_reachable f ==> wf_ssa (ircf_transform_function meta fns rma f)) /\
  (?ctx. copy_row_live origin shaped carry protected extra (ircf_transform_function meta fns rma f) ctx)
Proof
  pure_rewrite_tac[ircf_transform_function_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,icf_build_ctx meta fns rma f,[]) _` >>
  `copy_row_visit_fn (copy_row_visit_block ircf_copy_row_edit) f =
    FOLDL (\acc k. OPTION_BIND acc (\state. SOME (advance state k)))` by
    (AP_TERM_TAC >> simp[FUN_EQ_THM, FORALL_OPTION, FORALL_PROD,
       ircf_copy_row_visit, Abbr `advance`, LET_THM] >>
     rpt gen_tac >> pairarg_tac >> simp[]) >>
  Cases_on `FOLDL advance (F,icf_build_ctx meta fns rma f,[])
              (COUNT_LIST (LENGTH f.fn_blocks))` >>
  rename1 `FOLDL advance _ _ = result` >> PairCases_on `result` >>
  rename1 `FOLDL advance _ _ = (changed,ctx,bbs)` >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.SND] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`edit` |-> `ircf_copy_row_edit`, `init` |-> `icf_build_ctx meta fns rma f`]
    copy_row_visit_edit_result) >>
  impl_tac
  >- (conj_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> first_assum ACCEPT_TAC) >>
      conj_tac >- (ACCEPT_TAC ircf_copy_row_edit_ok) >>
      BETA_TAC >> RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM, pairTheory.UNCURRY] o BETA_RULE) >>
      conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, copy_row_total_fold]) >>
  disch_then (mp_tac o MATCH_MP (BETA_RULE copy_row_live_result)) >>
  BETA_TAC >> simp_tac bool_ss [LET_THM] >> strip_tac >> simp[] >>
  rename1 `next_ctx.icf_dfg = dfg_build_function (f with fn_blocks := bbs)` >>
  qexists_tac `next_ctx` >> fs[]
QED

Triviality ricf_copy_row_fn_step:
  (shaped ==> copy_row_extra_ok extra (ricf_copy_row_edit rule)) /\
  copy_row_live origin shaped carry protected extra f ctx /\
  ricf_function_step rule ctx f = SOME (c,next,g) ==>
  copy_row_live origin shaped carry protected extra g next /\ copy_row_fn_edit origin shaped carry protected f g
Proof
  simp_tac bool_ss [ricf_function_step_def, ricf_copy_row_visit, LET_THM] >>
  Cases_on `copy_row_visit_fn (copy_row_visit_block (ricf_copy_row_edit rule)) f
             (SOME (F,ctx,[])) (COUNT_LIST (LENGTH f.fn_blocks))`
  >- (RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM, pairTheory.UNCURRY] o BETA_RULE) >>
      asm_simp_tac bool_ss [OPTION_MAP_DEF, NOT_NONE_SOME]) >>
  rename1 `copy_row_visit_fn _ _ _ _ = SOME result` >> PairCases_on `result` >>
  rename1 `copy_row_visit_fn _ _ _ _ = SOME (changed,st,bbs)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM, pairTheory.UNCURRY]) >>
  asm_simp_tac bool_ss [OPTION_MAP_DEF, SOME_11, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND,
    pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `changed = c` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `st = next` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `f with fn_blocks := bbs = g` (SUBST_ALL_TAC o SYM) >>
  mp_tac (Q.INST [`edit` |-> `ricf_copy_row_edit rule`, `init` |-> `ctx`,
                  `changed` |-> `changed`, `ctx` |-> `st`] copy_row_visit_edit_result) >>
  impl_tac
  >- (conj_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> first_assum ACCEPT_TAC) >>
      conj_tac >- ACCEPT_TAC ricf_copy_row_edit_ok >>
      conj_tac
      >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      BETA_TAC >> asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY]) >>
  simp[]
QED

Triviality ricf_copy_row_fn_edit:
  (shaped ==> copy_row_extra_ok extra (ricf_copy_row_edit rule)) /\
  copy_row_live origin shaped carry protected extra f (icf_build_ctx meta fns rma f) /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  copy_row_fn_edit origin shaped carry protected f out /\
  (carry /\ all_reachable f ==> wf_ssa out) /\
  (?ctx. copy_row_live origin shaped carry protected extra out ctx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ricf_transform_function _ _ _ _ _ = SOME _` mp_tac >>
  pure_rewrite_tac [ricf_transform_function_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >> simp[]
  >- (strip_tac >> gvs[LIST_REL_refl, wf_ssa_def] >>
      qexists_tac `icf_build_ctx meta fns rma f` >> simp[]) >>
  rename1 `OWHILE guard advance start = SOME result` >>
  Cases_on `result` >> simp[] >>
  rename1 `OWHILE guard advance start = SOME (SOME final)` >>
  PairCases_on `final` >> simp[] >> strip_tac >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # icf_ctx # ir_function) option``]
    |> Q.INST [`P` |-> `OPTION_ALL (\(c,ctx,g). copy_row_live origin shaped carry protected extra g ctx /\ copy_row_fn_edit origin shaped carry protected f g)`]
    |> Q.SPECL [`guard`, `advance`, `start`]) >>
  impl_tac
  >- (conj_tac >- fs[Abbr `start`, LIST_REL_refl] >>
      simp[Abbr `advance`, FORALL_OPTION, pairTheory.FORALL_PROD] >>
      rpt gen_tac >> strip_tac >>
      rename1 `old_ctx.icf_dfg = dfg_build_function old_fn` >>
      Cases_on `ricf_function_step rule old_ctx old_fn` >> simp[] >>
      rename1 `ricf_function_step rule old_ctx old_fn = SOME result` >> PairCases_on `result` >>
      rename1 `ricf_function_step rule old_ctx old_fn = SOME (changed,ctx,g)` >>
      mp_tac (Q.INST [`f` |-> `old_fn`, `ctx` |-> `old_ctx`, `c` |-> `changed`,
        `next` |-> `ctx`, `g` |-> `g`] ricf_copy_row_fn_step) >>
      impl_tac
      >- (conj_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> first_assum ACCEPT_TAC) >>
          simp[]) >>
      strip_tac >>
      simp[] >>
      mp_tac (Q.INST [`g` |-> `old_fn`, `h` |-> `g`] copy_row_fn_edit_trans) >> simp[]) >>
  disch_then (qspec_then `SOME (final0,final1,final2)` mp_tac) >>
  simp_tac bool_ss [pairTheory.UNCURRY] >> simp[] >>
  strip_tac >>
  mp_tac (Q.INST [`g` |-> `final2`, `ctx` |-> `final1`] copy_row_live_result) >> simp[]
QED

Overload copy_row_protected[local] = ``
  \f v. ?i. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs``

Triviality copy_row_shape_init:
  o1_fn_shape_at ShapeO2 input_ctx f ==> copy_row_shape_live f
Proof
  simp[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  qpat_x_assum `inst_wf i` mp_tac >>
  asm_rewrite_tac[inst_wf_def, opcode_case_def] >> simp[]
QED

Triviality copy_row_live_init:
  o1_fn_shape_at ShapeO2 input_ctx f /\ wf_ssa f ==>
  copy_row_live f T T (copy_row_protected f) (K (K T)) f (icf_build_ctx meta fns rma f)
Proof
  strip_tac >> drule_then assume_tac copy_row_shape_init >>
  fs[icf_build_ctx_def, o1_fn_shape_at_def, wf_ssa_def, icf_multi_defined_vars_ssa,
     fn_shape_ok_at_def, wf_function_def]
QED

Triviality copy_row_pre_ssa_init:
  wf_function f /\ copy_row_shape_live f /\ extra f (icf_build_ctx meta fns rma f) ==>
  copy_row_live f T F (K F) extra f (icf_build_ctx meta fns rma f)
Proof
  simp[icf_build_ctx_def, wf_function_def]
QED

Overload copy_row_pre_ssa_result[local] = ``
  \f g extra.
    wf_function g /\ fn_inst_wf g /\
    copy_row_cfg g = copy_row_cfg f /\
    MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) /\
    (?ctx. ctx.icf_dfg = dfg_build_function g /\ extra g ctx) /\
    !j. MEM j (fn_insts g) ==>
        ?i. MEM i (fn_insts f) /\ j.inst_id = i.inst_id /\
            j.inst_outputs = i.inst_outputs /\
            (j.inst_opcode = i.inst_opcode /\
             MAP get_label j.inst_operands = MAP get_label i.inst_operands \/
             i.inst_opcode = MCOPY /\ j = mk_nop_inst i)``

Triviality copy_row_pre_ssa_result_intro:
  copy_row_fn_edit f T F (K F) f g /\
  (?ctx. copy_row_live f T F (K F) extra g ctx) ==>
  copy_row_pre_ssa_result f g extra /\ copy_row_shape_live g
Proof
  BETA_TAC >> strip_tac >>
  `MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f)` by
    (ONCE_REWRITE_TAC [LIST_EQ_REWRITE] >> fs[LIST_REL_EL_EQN, EL_MAP]) >>
  fs[] >> rw[]
  >- (goal_assum (drule_at Any) >> simp[]) >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  goal_assum (drule_at Any) >>
  BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> fs[] >>
  Cases_on `j.inst_opcode = x.inst_opcode` >> fs[] >>
  DISJ1_TAC >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`src` |-> `f`, `carry` |-> `F`] copy_walk_operand_list_labels)) >>
  first_assum ACCEPT_TAC
QED

Theorem ircf_transform_inst_shape_with:
  wf_function f /\ copy_row_shape_live f /\
  extra f (icf_build_ctx meta fns rma f) /\
  ircf_copy_row_extra_ok extra ==>
  copy_row_pre_ssa_result f (ircf_transform_function meta fns rma f) extra /\
  copy_row_shape_live (ircf_transform_function meta fns rma f)
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then (strip_assume_tac o SIMP_RULE bool_ss []) copy_row_pre_ssa_init >>
  mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `F`,
    `protected` |-> `K F`] ircf_copy_row_fn_edit) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> asm_simp_tac bool_ss [SOME_11] >>
               rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o MATCH_MP (BETA_RULE copy_row_pre_ssa_result_intro) o
     (fn th => CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th))) o BETA_RULE) >>
  simp[]
QED

Theorem ricf_transform_inst_shape_with:
  wf_function f /\ copy_row_shape_live f /\
  extra f (icf_build_ctx meta fns rma f) /\
  copy_row_extra_ok extra (ricf_copy_row_edit rule) /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  copy_row_pre_ssa_result f out extra /\ copy_row_shape_live out
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then (strip_assume_tac o SIMP_RULE bool_ss []) copy_row_pre_ssa_init >>
  mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `F`,
    `protected` |-> `K F`] ricf_copy_row_fn_edit) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> asm_simp_tac bool_ss [] >>
               rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o MATCH_MP (BETA_RULE copy_row_pre_ssa_result_intro) o
     (fn th => CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th))) o BETA_RULE) >>
  simp[]
QED

Theorem ircf_transform_shape_with:
  o1_fn_shape_at ShapeO2 input_ctx f /\
  extra f (icf_build_ctx meta fns rma f) /\
  ircf_copy_row_extra_ok extra ==>
  copy_row_pre_ssa_result f (ircf_transform_function meta fns rma f) extra
Proof
  BETA_TAC >> strip_tac >>
  drule_then assume_tac copy_row_shape_init >>
  mp_tac (SPEC_ALL ircf_transform_inst_shape_with) >>
  BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  fs[o1_fn_shape_at_def] >> metis_tac[]
QED

Theorem ricf_transform_shape_with:
  o1_fn_shape_at ShapeO2 input_ctx f /\
  extra f (icf_build_ctx meta fns rma f) /\
  copy_row_extra_ok extra (ricf_copy_row_edit rule) /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  copy_row_pre_ssa_result f out extra
Proof
  BETA_TAC >> strip_tac >>
  drule_then assume_tac copy_row_shape_init >>
  mp_tac (SPEC_ALL ricf_transform_inst_shape_with) >>
  BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  fs[o1_fn_shape_at_def] >> metis_tac[]
QED

Overload copy_row_phi_result[local] = ``
  \f g. copy_row_shape_live g /\
        MAP copy_row_block_phis g.fn_blocks = MAP copy_row_block_phis f.fn_blocks``

Theorem ircf_transform_shape_phis:
  o1_fn_shape_at ShapeO2 input_ctx f ==>
  copy_row_phi_result f (ircf_transform_function meta fns rma f)
Proof
  strip_tac >>
  mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `F`,
    `protected` |-> `K F`, `extra` |-> `K (K T)`] ircf_copy_row_fn_edit) >>
  BETA_TAC >> simp[] >>
  drule_then assume_tac copy_row_shape_init >>
  fs[o1_fn_shape_at_def, wf_function_def, icf_build_ctx_def] >> metis_tac[]
QED

Theorem ricf_transform_shape_phis:
  o1_fn_shape_at ShapeO2 input_ctx f /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  copy_row_phi_result f out
Proof
  strip_tac >>
  mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `F`,
    `protected` |-> `K F`, `extra` |-> `K (K T)`] ricf_copy_row_fn_edit) >>
  BETA_TAC >> simp[] >>
  drule_then assume_tac copy_row_shape_init >>
  fs[o1_fn_shape_at_def, wf_function_def, icf_build_ctx_def] >> metis_tac[]
QED

Triviality ircf_copy_row_step_edit:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f ==>
  copy_row_fn_edit f T T (copy_row_protected f) f out.fpo_function /\
  (all_reachable f ==> wf_ssa out.fpo_function) /\
  copy_row_cert_live f out.fpo_function
Proof
  strip_tac >> drule_all copy_row_live_init >>
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `T`, `protected` |-> `copy_row_protected f`,
    `extra` |-> `K (K T)`,
    `meta` |-> `icf_fn_meta_of unit.cu_context`,
    `fns` |-> `unit.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze unit.cu_context`]
    ircf_copy_row_fn_edit) >> simp[] >> metis_tac[]
QED

Triviality ricf_copy_row_step_edit:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f ==>
  copy_row_fn_edit f T T (copy_row_protected f) f out.fpo_function /\
  (all_reachable f ==> wf_ssa out.fpo_function) /\
  copy_row_cert_live f out.fpo_function
Proof
  strip_tac >> drule_all copy_row_live_init >>
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  rename1 `ricf_transform_function _ _ _ _ _ = SOME dest` >>
  mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `T`, `protected` |-> `copy_row_protected f`,
    `extra` |-> `K (K T)`, `out` |-> `dest`,
    `meta` |-> `icf_fn_meta_of unit.cu_context`,
    `fns` |-> `unit.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze unit.cu_context`]
    ricf_copy_row_fn_edit |> Q.INST [
      `rule` |-> `copyForwardingBlockDefs$icf_pin_block unit.cu_context.ctx_functions`]) >> simp[] >> metis_tac[]
QED

Triviality copy_row_edit_add:
  copy_row_fn_edit origin T T protected f g /\ EVERY copy_row_add_ok (fn_insts f) ==>
  EVERY copy_row_add_ok (fn_insts g)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[] >> metis_tac[]
QED

Triviality copy_row_edit_opcode:
  copy_row_fn_edit origin shaped carry protected f g /\ op <> NOP /\
  EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts g)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[] >> metis_tac[]
QED

Theorem ircf_transform_wf_cfg_opcodes:
  wf_function f ==>
  wf_function (ircf_transform_function meta fns rma f) /\
  copy_row_cfg (ircf_transform_function meta fns rma f) = copy_row_cfg f /\
  (!op. op <> NOP /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
        EVERY (\i. i.inst_opcode <> op) (fn_insts (ircf_transform_function meta fns rma f)))
Proof
  strip_tac >>
  `copy_row_fn_edit f F F (K F) f (ircf_transform_function meta fns rma f)` by
    (mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `F`, `carry` |-> `F`, `protected` |-> `K F`, `extra` |-> `K (K T)`] ircf_copy_row_fn_edit) >>
     fs[wf_function_def, icf_build_ctx_def]) >>
  drule_all_then assume_tac (BETA_RULE copy_row_edit_wf) >>
  simp[] >> rpt strip_tac >>
  irule (Q.INST [`origin` |-> `f`, `shaped` |-> `F`, `carry` |-> `F`, `protected` |-> `K F`, `f` |-> `f`] copy_row_edit_opcode) >>
  asm_simp_tac bool_ss [] >> qexists_tac `f` >> fs[]
QED

Theorem ricf_transform_wf_cfg_opcodes:
  wf_function f /\ ricf_transform_function rule meta fns rma f = SOME out ==>
  wf_function out /\ copy_row_cfg out = copy_row_cfg f /\
  (!op. op <> NOP /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
        EVERY (\i. i.inst_opcode <> op) (fn_insts out))
Proof
  strip_tac >>
  `copy_row_fn_edit f F F (K F) f out` by
    (mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `F`, `carry` |-> `F`, `protected` |-> `K F`, `extra` |-> `K (K T)`] ricf_copy_row_fn_edit) >>
     fs[wf_function_def, icf_build_ctx_def]) >>
  drule_all_then assume_tac (BETA_RULE copy_row_edit_wf) >>
  simp[] >> rpt strip_tac >>
  irule (Q.INST [`origin` |-> `f`, `shaped` |-> `F`, `carry` |-> `F`, `protected` |-> `K F`, `f` |-> `f`] copy_row_edit_opcode) >>
  asm_simp_tac bool_ss [] >> qexists_tac `f` >> fs[]
QED

Theorem o2_ircf_pre_fmp_syntax_ok:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ pre_fmp_syntax_ok f ==>
  pre_fmp_syntax_ok out.fpo_function
Proof
  strip_tac >> drule_all ircf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_syntax >> qexists_tac `f` >> fs[]
QED

Theorem o2_ricf_pre_fmp_syntax_ok:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ pre_fmp_syntax_ok f ==>
  pre_fmp_syntax_ok out.fpo_function
Proof
  strip_tac >> drule_all ricf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_syntax >> qexists_tac `f` >> fs[]
QED

Theorem o2_ircf_no_label_second_add:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
    (fn_insts out.fpo_function)
Proof
  strip_tac >> drule_all ircf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_add >> goal_assum (drule_at Any) >>
  map_every qexists_tac [`f`, `copy_row_protected f`] >> fs[]
QED

Theorem o2_ricf_no_label_second_add:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
    (fn_insts out.fpo_function)
Proof
  strip_tac >> drule_all ricf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_add >> goal_assum (drule_at Any) >>
  map_every qexists_tac [`f`, `copy_row_protected f`] >> fs[]
QED

Theorem o2_ircf_opcode_absence:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ op <> NOP /\
  EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  metis_tac[ircf_transform_wf_cfg_opcodes]
QED

Theorem o2_ricf_opcode_absence:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ op <> NOP /\
  EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  metis_tac[ricf_transform_wf_cfg_opcodes]
QED

Theorem o2_ircf_all_reachable:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  all_reachable out.fpo_function
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  irule copy_row_same_cfg_reachable >> qexists_tac `f` >>
  metis_tac[BETA_RULE ircf_transform_wf_cfg_opcodes]
QED

Theorem o2_ricf_all_reachable:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  all_reachable out.fpo_function
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  irule copy_row_same_cfg_reachable >> qexists_tac `f` >>
  metis_tac[BETA_RULE ricf_transform_wf_cfg_opcodes]
QED

Theorem o2_ircf_wf_ssa:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  wf_ssa out.fpo_function
Proof
  strip_tac >> drule_all_then strip_assume_tac ircf_copy_row_step_edit >> simp[]
QED

Theorem o2_ricf_wf_ssa:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  wf_ssa out.fpo_function
Proof
  strip_tac >> drule_all_then strip_assume_tac ricf_copy_row_step_edit >> simp[]
QED

Triviality copy_walk_data_label:
  MAP get_label j.inst_operands = MAP get_label i.inst_operands /\
  inst_shape_ok_at ShapeO2 j /\ j.inst_opcode = i.inst_opcode /\
  fn_data_label_operand i l ==>
  fn_data_label_operand j l
Proof
  simp[fn_data_label_operand_def] >> strip_tac >>
  Cases_on `j.inst_operands` >> fs[] >>
  Cases_on `t` >> fs[] >>
  Cases_on `t'` >> fs[] >> gvs[] >>
  Cases_on `h` >> gvs[get_label_def, inst_shape_ok_at_def, o2_label_positions_ok_def] >>
  Cases_on `h'` >> gvs[get_label_def]
QED

Theorem copy_walk_mem_labels:
  MEM (SOME l) (MAP get_label xs) <=> MEM (Label l) xs
Proof
  Induct_on `xs` >> simp[] >> Cases_on `h` >> simp[get_label_def] >> metis_tac[]
QED

Theorem copy_row_inst_label_projection:
  inst_shape_ok_at ShapeO2 j /\ inst_label_refs_ok_at ShapeO2 labels i /\
  (i.inst_opcode = INVOKE ==>
    ?l rest. i.inst_operands = Label l :: rest /\ MEM l names) /\
  (j.inst_opcode = i.inst_opcode /\
    MAP get_label j.inst_operands = MAP get_label i.inst_operands \/
    i.inst_opcode = MCOPY /\ j = mk_nop_inst i) ==>
  inst_label_refs_ok_at ShapeO2 labels j /\
  (j.inst_opcode = INVOKE ==>
    ?l rest. j.inst_operands = Label l :: rest /\ MEM l names)
Proof
  strip_tac
  >- (conj_tac
      >- (fs[inst_label_refs_ok_at_def] >> rpt strip_tac >>
          `MEM (Label l) i.inst_operands` by metis_tac[copy_walk_mem_labels] >>
          metis_tac[copy_walk_data_label]) >>
      disch_tac >> fs[] >> Cases_on `j.inst_operands` >> fs[] >>
      Cases_on `h` >> gvs[get_label_def]) >>
  gvs[mk_nop_inst_def, inst_label_refs_ok_at_def]
QED

Triviality copy_row_inst_certificate:
  copy_row_inst_edit f T T protected i j /\ walk_cert_inst ShapeO2 ctx f s i ==>
  walk_cert_inst ShapeO2 ctx f s j
Proof
  strip_tac >>
  `inst_wf j /\ j.inst_opcode <> DRET /\ inst_shape_ok_at ShapeO2 j` by
    (mp_tac (Q.INST [`origin` |-> `f`, `carry` |-> `T`] copy_row_edit_inst_shape) >> fs[walk_cert_inst_def]) >>
  Cases_on `j.inst_opcode = i.inst_opcode`
  >- (
    fs[walk_cert_inst_def] >>
    `MAP get_label j.inst_operands = MAP get_label i.inst_operands` by
      metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`carry` |-> `T`] copy_walk_operand_list_labels)] >>
    mp_tac (Q.INST [`names` |-> `ctx_fn_names ctx`, `labels` |-> `fn_labels f`]
      copy_row_inst_label_projection) >> simp[]) >>
  gvs[walk_cert_inst_def, mk_nop_inst_def, inst_label_refs_ok_at_def, is_param_opcode_def]
QED

Overload copy_walk_retpc_writer[local] = ``
  \f i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var f) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
     ?v. retpc_var f v /\ MEM (Var v) i.inst_operands)``

Triviality copy_row_retpc_filter:
  !xs ys. LIST_REL (copy_row_inst_edit f T T protected) xs ys /\
    EVERY inst_wf xs /\
    EVERY (\i. EXISTS (retpc_var f) i.inst_outputs ==> copy_walk_chain_writer f i) xs ==>
    FILTER (copy_walk_retpc_writer f) ys = FILTER (copy_walk_retpc_writer f) xs
Proof
  Induct >> namedCases_on `ys` ["", "j js"] >>
  simp_tac bool_ss [LIST_REL_def, FILTER, EVERY_DEF] >>
  gen_tac >> BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `inst_wf i` >>
  `copy_walk_retpc_writer f i \/ copy_walk_retpc_writer f j ==> i = j` by
    (strip_tac >>
     mp_tac (Q.INST [`origin` |-> `f`] copy_row_edit_retpc_chain) >>
     gvs[mk_nop_inst_def] >> metis_tac[]) >>
  `FILTER (copy_walk_retpc_writer f) js = FILTER (copy_walk_retpc_writer f) xs` by
    (BETA_TAC >> first_x_assum irule >> BETA_TAC >> asm_simp_tac bool_ss []) >>
  BETA_TAC >> IF_CASES_TAC >> IF_CASES_TAC >> asm_simp_tac bool_ss [] >>
  metis_tac[]
QED

Triviality copy_row_retpc_shape:
  copy_row_fn_edit f T T protected f g /\ fn_inst_wf f /\
  reachable_fn f = f /\ reachable_fn g = g /\
  retpc_shape_ok f /\ opaque_use_ok g /\
  (!v. retpc_var g v <=> retpc_var f v) ==>
  retpc_shape_ok g
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `dst` |-> `g`] retpc_frame_transport) >>
  impl_tac >- (
    asm_simp_tac bool_ss [] >> rpt conj_tac
    >- (mp_tac (Q.SPECL [`fn_insts f`, `fn_insts g`] copy_row_retpc_filter) >>
        BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
        impl_tac
        >- (conj_tac >- first_assum ACCEPT_TAC >>
            fs[EVERY_MEM, retpc_shape_ok_def, EXISTS_MEM] >>
            metis_tac[fn_inst_wf_def, fn_insts_mem_block, MEM]) >>
        disch_then ACCEPT_TAC)
    >- (simp_tac bool_ss [EVERY_MEM] >> rpt gen_tac >>
        rpt disch_tac >>
        drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
        RULE_ASSUM_TAC BETA_RULE >>
        rename1 `MEM old (fn_insts f)` >>
        `i.inst_opcode = old.inst_opcode` by
          (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >> fs[]) >>
        qpat_x_assum `retpc_shape_ok f` (mp_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
        asm_rewrite_tac [] >>
        disch_then (qspec_then `old` mp_tac o CONJUNCT1) >>
        impl_tac >- metis_tac[] >>
        strip_tac >> fs[] >>
        rename1 `retpc_var f marked` >>
        mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`origin` |-> `f`, `v` |-> `marked`,
          `ys` |-> `i.inst_operands`] copy_walk_retpc_last)) >>
        simp[] >> metis_tac[]) >>
    simp[EVERY_MEM] >> metis_tac[opaque_use_ok_retpc_use]) >>
  simp[]
QED

Theorem copy_row_first_block_no_phi:
  MAP copy_row_block_phis g.fn_blocks = MAP copy_row_block_phis f.fn_blocks /\
  f.fn_blocks <> [] /\ first_block_no_phi f ==>
  first_block_no_phi g
Proof
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  gvs[first_block_no_phi_def, GSYM FILTER_EQ_NIL] >> metis_tac[]
QED

Triviality copy_row_walk_certificate:
  o1_fn_shape_at ShapeO2 ctx f /\ wf_ssa f /\ all_reachable f /\
  copy_row_fn_edit f T T protected f out.fpo_function /\
  wf_ssa out.fpo_function /\ copy_row_cert_live f out.fpo_function /\
  out.fpo_label_map = [] /\ out.fpo_supply = s ==>
  walk_cert ShapeO2 px ctx s f out
Proof
  qabbrev_tac `g = out.fpo_function` >>
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  `wf_function g` by
    (mp_tac (Q.INST [`origin` |-> `f`, `shaped` |-> `T`, `carry` |-> `T`]
        copy_row_edit_wf) >> fs[]) >>
  `all_reachable g` by metis_tac[copy_row_same_cfg_reachable] >>
  `reachable_fn f = f /\ reachable_fn g = g` by metis_tac[mssa_reachable_fn_identity] >>
  `EVERY bb_well_formed g.fn_blocks /\ fn_inst_ids_distinct g` by fs[wf_function_def, EVERY_MEM] >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `first_block_no_phi g` by
    (mp_tac (SPEC_ALL copy_row_first_block_no_phi) >> fs[o1_fn_shape_at_def]) >>
  `retpc_shape_ok f ==> retpc_shape_ok g` by
    (mp_tac (SPEC_ALL copy_row_retpc_shape) >> fs[o1_fn_shape_at_def]) >>
  `EVERY (walk_cert_inst ShapeO2 ctx f s) (fn_insts g)` by
    (drule_then assume_tac (Q.INST [`s` |-> `s`] (SPEC_ALL walk_cert_insts_self)) >>
     fs[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     mp_tac (Q.INST [`i` |-> `x`, `j` |-> `e`] copy_row_inst_certificate) >>
     BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> fs[] >> metis_tac[]) >>
  qpat_assum `Abbrev (g = _)` (fn th =>
    simp[walk_cert_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  fs[fn_labels_def] >> metis_tac[]
QED

Theorem o2_ircf_walk_cert:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ o2_fn_row 23 f ==>
  walk_cert ShapeO2 px unit.cu_context s f out
Proof
  strip_tac >>
  `wf_ssa f /\ all_reachable f` by fs[o2_fn_row_def] >>
  drule_all_then strip_assume_tac ircf_copy_row_step_edit >>
  `out.fpo_label_map = [] /\ out.fpo_supply = s` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `protected` |-> `copy_row_protected f`]
    copy_row_walk_certificate) >> fs[]
QED

Theorem o2_ricf_walk_cert:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ o2_fn_row 24 f ==>
  walk_cert ShapeO2 px unit.cu_context s f out
Proof
  strip_tac >>
  `wf_ssa f /\ all_reachable f` by fs[o2_fn_row_def] >>
  drule_all_then strip_assume_tac ricf_copy_row_step_edit >>
  `out.fpo_label_map = [] /\ out.fpo_supply = s` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `protected` |-> `copy_row_protected f`]
    copy_row_walk_certificate) >> fs[]
QED
