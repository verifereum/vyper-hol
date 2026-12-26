Theory o2ForwardingPreSsa
Ancestors
  o2RowCopyForwarding o2ForwardingMakeSsaInput o2ForwardingRetpc o2ForwardingPreFmp
  o2ForwardingGasShape
  invokeCopyFwdDefiniteAssignment o1PassContract o2PassContract
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdPlan readonlyInvokeCopyFwdDefs
  invokeCopyFwdCommonDefs
  venomWf venomInst venomState venomExecSemantics callLayoutDefs dretDesugarDefs passSharedDefs
  invokeCopyFwdOperandEdits invokeCopyFwdTransport readonlyMemoryArgsOrigin
  venomWfProps venomFnInstsProofs venomExecProofs cfgWf indexedLists
  finite_map pred_set list option pair arithmetic

val invoke_outputs_disjoint = ``\i.
  i.inst_opcode = INVOKE ==>
  ALL_DISTINCT i.inst_outputs /\
  EVERY (\op. !v. op = Var v ==> ~MEM v i.inst_outputs) (TL i.inst_operands)``

Triviality assign_root_not_multi_defined:
  !md dfg visited v root.
    icf_assign_root md dfg visited v = SOME root ==> root NOTIN md
Proof
  recInduct icf_assign_root_ind >> rpt gen_tac >> strip_tac >> gen_tac >>
  PURE_ONCE_REWRITE_TAC[icf_assign_root_observation] >>
  Cases_on `v IN md` >> asm_simp_tac bool_ss [NOT_NONE_SOME] >>
  Cases_on `v IN visited` >> asm_simp_tac bool_ss [SOME_11]
  >- metis_tac[] >>
  Cases_on `icf_assign_predecessor dfg v` >>
  asm_simp_tac bool_ss [option_case_def, SOME_11]
  >- metis_tac[] >>
  strip_tac >> gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality forwarding_root_not_output:
  wf_function f /\ MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\
  n < LENGTH bb.bb_instructions /\
  def_on_all_paths f bb (SOME (EL n bb.bb_instructions)) v /\
  v NOTIN icf_multi_defined_vars f ==>
  ~MEM v (EL n bb.bb_instructions).inst_outputs
Proof
  strip_tac >> strip_tac >>
  drule_all_then strip_assume_tac def_on_all_paths_first_witness >>
  `MEM (EL n bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `MEM (EL n bb.bb_instructions) (fn_insts f) /\ MEM di (fn_insts f)` by
    metis_tac[MEM_fn_insts] >>
  `?defs. FLOOKUP (fn_var_defs f) v = SOME defs /\
    MEM (EL n bb.bb_instructions) defs /\ MEM di defs` by
    metis_tac[fn_var_defs_mem, SOME_11] >>
  `di = EL n bb.bb_instructions` by
    (Cases_on `defs` >> gvs[icf_multi_defined_vars_def] >>
     Cases_on `t` >> gvs[]) >>
  `db = bb` by metis_tac[wf_function_instruction_block, EL_MEM] >>
  gvs[] >>
  `i = n /\ j = n` by metis_tac[inst_ids_el_eq, wf_function_def, LESS_TRANS] >>
  gvs[]
QED

Triviality forwarding_invoke_disjoint_edit:
  wf_function f /\ fn_inst_wf f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  EVERY (^invoke_outputs_disjoint) (fn_insts f) /\
  LENGTH xs = LENGTH bb.bb_instructions /\
  (!n. n < LENGTH xs /\ (EL n xs).inst_opcode = INVOKE ==>
    (EL n bb.bb_instructions).inst_opcode = INVOKE /\
    (EL n xs).inst_outputs = (EL n bb.bb_instructions).inst_outputs /\
    !v. MEM (Var v) (EL n xs).inst_operands ==>
      MEM (Var v) (EL n bb.bb_instructions).inst_operands \/
      (v NOTIN icf_multi_defined_vars f /\
       def_on_all_paths f bb (SOME (EL n bb.bb_instructions)) v)) ==>
  EVERY (^invoke_outputs_disjoint) xs
Proof
  BETA_TAC >> strip_tac >>
  PURE_ONCE_REWRITE_TAC[EVERY_MEM] >> gen_tac >>
  disch_then (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> gvs[] >> strip_tac >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  qabbrev_tac `old = EL n bb.bb_instructions` >>
  `n < LENGTH bb.bb_instructions /\ old.inst_opcode = INVOKE /\
   (EL n xs).inst_outputs = old.inst_outputs` by metis_tac[] >>
  `MEM old bb.bb_instructions` by simp[Abbr `old`, EL_MEM] >>
  `inst_wf old` by metis_tac[fn_inst_wf_def] >>
  `?name args. old.inst_operands = Label name :: args` by
    (qpat_x_assum `inst_wf old` mp_tac >> simp[inst_wf_def]) >>
  qpat_x_assum `EVERY _ (fn_insts f)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `old` mp_tac) >>
  simp[] >> impl_tac >- metis_tac[MEM_fn_insts] >>
  simp[EVERY_MEM] >> strip_tac >>
  rpt strip_tac >>
  `MEM (Var v) (EL n xs).inst_operands` by metis_tac[MEM_TL] >>
  `MEM (Var v) old.inst_operands \/
   v NOTIN icf_multi_defined_vars f /\ def_on_all_paths f bb (SOME old) v` by metis_tac[] >>
  gvs[] >> fs[all_reachable_def, Abbr `old`] >>
  metis_tac[forwarding_root_not_output]
QED

Triviality ircf_forwarding_invoke_disjoint:
  wf_function f /\ fn_inst_wf f /\ make_ssa_input_ok f /\ MEM bb f.fn_blocks /\
  ctx.icf_multi_defined = icf_multi_defined_vars f /\ ctx.icf_dfg = dfg_build_function f /\
  EVERY (^invoke_outputs_disjoint) (fn_insts f) /\
  ircf_try_forward ctx bb k = SOME xs ==>
  EVERY (^invoke_outputs_disjoint) xs
Proof
  BETA_TAC >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  `fn_defs_reach_uses f` by fs[make_ssa_input_ok_def] >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then assume_tac ircf_try_forward_inst_fields >>
  drule_all_then strip_assume_tac ircf_forwarded_operands >>
  irule (BETA_RULE forwarding_invoke_disjoint_edit) >>
  qexistsl_tac [`bb`, `f`] >> fs[make_ssa_input_ok_def] >>
  rpt strip_tac >>
  `n <> k` by (strip_tac >> gvs[mk_nop_inst_def]) >>
  `n < LENGTH bb.bb_instructions` by fs[] >>
  `(EL n bb.bb_instructions).inst_opcode = INVOKE /\
   (EL n xs).inst_outputs = (EL n bb.bb_instructions).inst_outputs` by metis_tac[] >>
  simp[] >> rpt strip_tac >>
  `MEM (Var v) (EL n bb.bb_instructions).inst_operands \/ k < n /\ v = root`
    by metis_tac[] >>
  gvs[] >> disj2_tac >> conj_tac
  >- metis_tac[assign_root_not_multi_defined] >>
  irule icf_assign_root_available_at_later_inst >> simp[] >>
  qexistsl_tac [`k`, `src`, `{}`] >> simp[]
QED

Triviality ricf_var_source_root:
  ricf_event_ok e bb /\ ricf_event_source e bb = Var root ==>
  ?v. MEM (Var v) (ricf_event_copy e bb).inst_operands /\
      icf_assign_root e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg {} v = SOME root
Proof
  strip_tac >> drule_then strip_assume_tac ricf_event_copy_shape >>
  qpat_x_assum `ricf_event_ok _ _` mp_tac >>
  simp[ricf_event_ok_def, ricf_try_forward_def] >>
  strip_tac >> gvs[ricf_event_copy_def, AllCaseEqs()] >>
  Cases_on `e.rfe_source` >>
  gvs[ricf_event_source_def, icf_assign_root_op_def, AllCaseEqs()] >>
  Cases_on `src` >> gvs[icf_assign_root_op_def, AllCaseEqs()] >>
  rename1 `icf_assign_root _ _ {} source = SOME root` >>
  qexists_tac `source` >> simp[]
QED

Triviality ricf_forwarding_invoke_disjoint:
  wf_function f /\ fn_inst_wf f /\ make_ssa_input_ok f /\ MEM bb f.fn_blocks /\
  e.rfe_ctx.icf_multi_defined = icf_multi_defined_vars f /\
  e.rfe_ctx.icf_dfg = dfg_build_function f /\
  EVERY (^invoke_outputs_disjoint) (fn_insts f) /\ ricf_event_ok e bb ==>
  EVERY (^invoke_outputs_disjoint) (ricf_event_apply e bb).bb_instructions
Proof
  BETA_TAC >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  `fn_defs_reach_uses f` by fs[make_ssa_input_ok_def] >>
  drule_all_then strip_assume_tac ricf_forwarded_operands >>
  irule (BETA_RULE forwarding_invoke_disjoint_edit) >>
  qexistsl_tac [`bb`, `f`] >> fs[make_ssa_input_ok_def] >>
  gen_tac >> strip_tac >>
  `n < LENGTH bb.bb_instructions` by fs[] >>
  drule_then (qspec_then `e` mp_tac) ricf_event_opcode >>
  drule_then (qspec_then `e` mp_tac) ricf_event_outputs >>
  Cases_on `n = e.rfe_index` >> gvs[] >> rpt strip_tac >>
  `MEM (Var v) (EL n bb.bb_instructions).inst_operands \/
   e.rfe_index < n /\ ricf_event_source e bb = Var v` by metis_tac[] >>
  gvs[] >>
  `?source. MEM (Var source) (EL e.rfe_index bb.bb_instructions).inst_operands /\
     icf_assign_root (icf_multi_defined_vars f) (dfg_build_function f) {} source = SOME v` by
    (mp_tac (Q.INST [`root` |-> `v`] ricf_var_source_root) >>
     simp[ricf_event_copy_def]) >>
  rename1 `icf_assign_root _ _ {} source = SOME v` >>
  `def_on_all_paths f bb (SOME (EL n bb.bb_instructions)) v` by
    (mp_tac (Q.INST [`fn` |-> `f`, `i` |-> `e.rfe_index`, `j` |-> `n`,
      `v` |-> `source`, `root` |-> `v`, `visited` |-> `{}`]
      icf_assign_root_available_at_later_inst) >>
     simp[]) >>
  metis_tac[assign_root_not_multi_defined]
QED

val pre_ssa_facts = ``\f.
  make_ssa_input_ok f /\ pre_fmp_syntax_ok f /\ retpc_shape_ok f /\ opaque_use_ok f``

val pre_ssa_extra = ``\root f ctx.
  ^pre_ssa_facts f /\ ctx.icf_multi_defined = icf_multi_defined_vars f /\
  (!v. gas_var f v ==> gas_var root v) /\
  (EVERY (^invoke_outputs_disjoint) (fn_insts root) ==>
   EVERY (^invoke_outputs_disjoint) (fn_insts f))``

val cfg_projection = ``\f. MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks``

val edit_preserves = ``\edit.
  !ctx live pre bb post k xs.
    wf_function live /\ fn_inst_wf live /\
    ctx.icf_dfg = dfg_build_function live /\
    live.fn_blocks = pre ++ [bb] ++ post /\ ^pre_ssa_extra root live ctx /\
    edit ctx live bb (k : num) xs /\
    ^cfg_projection (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post) =
      ^cfg_projection live /\
    MAP (\i. i.inst_outputs) (fn_insts (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post)) =
      MAP (\i. i.inst_outputs) (fn_insts live) ==>
    ^pre_ssa_extra root (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post)
      (ctx with icf_dfg := dfg_build_function (live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post))``

val retpc_edit = ``\f i j.
  ((\i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var f) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var f v /\ MEM (Var v) i.inst_operands)) i \/
   (\i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var f) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var f v /\ MEM (Var v) i.inst_operands)) j ==> i = j) /\
  (MEM j.inst_opcode [RET; RETFMP; DRET] ==>
    ?front v. j.inst_operands = front ++ [Var v] /\ retpc_var f v) /\
  (!v. retpc_var f v /\ MEM (Var v) j.inst_operands ==> retpc_use_ok j v)``

val pre_fmp_origin = ``\old new.
  old.inst_opcode = MCOPY /\ new.inst_opcode = NOP \/
  new.inst_opcode = old.inst_opcode /\
  (new.inst_opcode = SETFMP ==> new = old)``

Triviality pre_ssa_facts_replace_block:
  ^pre_ssa_facts f /\ fn_inst_wf f /\ fn_defs_reach_uses g /\
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  ^cfg_projection g = ^cfg_projection f /\
  MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) /\
  FILTER (\i. i.inst_opcode = PHI) xs = FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions /\
  LIST_REL (^retpc_edit f) bb.bb_instructions xs /\
  LIST_REL (^pre_fmp_origin) bb.bb_instructions xs ==>
  ^pre_ssa_facts g
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then strip_assume_tac forwarding_replace_block_make_ssa_input >>
  drule_all_then strip_assume_tac (BETA_RULE forwarding_replace_block_retpc) >>
  drule_all_then assume_tac (BETA_RULE forwarding_replace_block_pre_fmp) >>
  asm_simp_tac bool_ss []
QED

Triviality pre_ssa_reachable:
  make_ssa_input_ok f /\ fn_inst_wf f ==> reachable_fn f = f
Proof
  strip_tac >> irule make_ssa_input_ok_reachable_fn >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `fn_inst_wf f` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
  rename1 `MEM bb f.fn_blocks` >> rename1 `MEM i bb.bb_instructions` >>
  disch_then (qspecl_then [`bb`, `i`] mp_tac) >> simp[Once inst_wf_def]
QED

Triviality every_insts_replace_block:
  f.fn_blocks = pre ++ [bb] ++ post /\ EVERY P (fn_insts f) /\
  EVERY P next.bb_instructions ==>
  EVERY P (fn_insts (f with fn_blocks := pre ++ [next] ++ post))
Proof
  strip_tac >>
  qpat_x_assum `f.fn_blocks = _` (fn blocks =>
    qpat_x_assum `EVERY P (fn_insts f)`
      (mp_tac o SIMP_RULE (srw_ss()) [fn_insts_def,
        venomFnInstsProofsTheory.fn_insts_blocks_flat, blocks, EVERY_FLAT, EVERY_MAP])) >>
  simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP]
QED

Triviality ircf_pre_ssa_extra:
  ^edit_preserves (\ctx live bb k xs. ircf_try_forward ctx bb k = SOME xs)
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  qabbrev_tac `g = live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post` >>
  `MEM bb live.fn_blocks` by simp[] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `reachable_fn live = live` by metis_tac[pre_ssa_reachable] >>
  `fn_defs_reach_uses live` by fs[make_ssa_input_ok_def] >>
  mp_tac (BETA_RULE (Q.INST [`updated` |-> `g`] ircf_edit_definite_assignment)) >>
  impl_tac >- (markerLib.UNABBREV_TAC "g" >> simp[]) >>
  simp[] >> strip_tac >>
  drule_all_then assume_tac ircf_edit_preserves_phis >>
  drule_all_then assume_tac (BETA_RULE ircf_retpc_block_edit) >>
  drule_all_then assume_tac (BETA_RULE ircf_pre_fmp_block_edit) >>
  drule_all_then assume_tac (BETA_RULE ircf_gas_block_edit) >>
  `!v. gas_var g v ==> gas_var live v` by
    (mp_tac (BETA_RULE (Q.INST [`f` |-> `live`] forwarding_replace_block_gas)) >>
     simp[Abbr `g`]) >>
  `EVERY (^invoke_outputs_disjoint) (fn_insts root) ==>
    EVERY (^invoke_outputs_disjoint) (fn_insts g)` by
    (strip_tac >>
     `EVERY (^invoke_outputs_disjoint) xs` by
       (mp_tac (BETA_RULE (Q.INST [`f` |-> `live`] ircf_forwarding_invoke_disjoint)) >>
        fs[]) >>
     mp_tac (BETA_RULE (Q.INST [`P` |-> `^invoke_outputs_disjoint`,
       `f` |-> `live`, `next` |-> `bb with bb_instructions := xs`]
       every_insts_replace_block)) >>
     fs[Abbr `g`]) >>
  mp_tac (BETA_RULE (Q.INST [`f` |-> `live`] pre_ssa_facts_replace_block)) >>
  impl_tac >- (markerLib.UNABBREV_TAC "g" >> simp[]) >>
  markerLib.UNABBREV_TAC "g" >> simp[] >> metis_tac[]
QED

Triviality ricf_pre_ssa_extra:
  ^edit_preserves (\ctx live bb k xs.
    OPTION_MAP (OPTION_MAP (\(src,sites).
      ricf_apply_forward bb.bb_instructions k
        (case src of SOME v => Var v | NONE => EL 1 (EL k bb.bb_instructions).inst_operands)
        sites))
      (ricf_try_forward rule ctx live bb k) = SOME (SOME xs))
Proof
  BETA_TAC >> simp[AllCaseEqs(), PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME forwarding)` >>
  PairCases_on `forwarding` >> fs[] >>
  qabbrev_tac `edit_event = <|rfe_ctx := ctx; rfe_rule := rule; rfe_live_fn := live;
    rfe_index := k; rfe_source := forwarding0; rfe_sites := forwarding1|>` >>
  `ricf_event_ok edit_event bb /\ edit_event.rfe_ctx = ctx` by
    simp[Abbr `edit_event`, ricf_event_ok_def] >>
  `edit_event.rfe_ctx.icf_dfg = dfg_build_function live` by simp[] >>
  `ricf_event_apply edit_event bb = bb with bb_instructions :=
    ricf_apply_forward bb.bb_instructions k
      (case forwarding0 of NONE => EL 1 (EL k bb.bb_instructions).inst_operands | SOME v => Var v) forwarding1` by
    simp[Abbr `edit_event`, ricf_event_apply_def, ricf_event_source_def] >>
  qabbrev_tac `g = live with fn_blocks := pre ++ [ricf_event_apply edit_event bb] ++ post` >>
  `MEM bb live.fn_blocks` by simp[] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `reachable_fn live = live` by metis_tac[pre_ssa_reachable] >>
  `fn_defs_reach_uses live` by fs[make_ssa_input_ok_def] >>
  mp_tac (BETA_RULE (Q.INST [`updated` |-> `g`, `edit` |-> `edit_event`]
      ricf_edit_definite_assignment)) >>
  impl_tac >- (markerLib.UNABBREV_TAC "g" >> simp[]) >>
  simp[] >> strip_tac >>
  drule_all_then assume_tac ricf_edit_preserves_phis >>
  drule_all_then assume_tac (BETA_RULE ricf_retpc_block_edit) >>
  drule_all_then assume_tac (BETA_RULE ricf_pre_fmp_block_edit) >>
  drule_all_then assume_tac (BETA_RULE ricf_gas_block_edit) >>
  `!v. gas_var g v ==> gas_var live v` by
    (mp_tac (BETA_RULE (Q.INST [`f` |-> `live`,
       `xs` |-> `(ricf_event_apply edit_event bb).bb_instructions`]
       forwarding_replace_block_gas)) >> simp[Abbr `g`]) >>
  `EVERY (^invoke_outputs_disjoint) (fn_insts root) ==>
    EVERY (^invoke_outputs_disjoint) (fn_insts g)` by
    (strip_tac >>
     `EVERY (^invoke_outputs_disjoint) (ricf_event_apply edit_event bb).bb_instructions` by
       (mp_tac (BETA_RULE (Q.INST [`f` |-> `live`, `e` |-> `edit_event`]
          ricf_forwarding_invoke_disjoint)) >> fs[]) >>
     mp_tac (BETA_RULE (Q.INST [`P` |-> `^invoke_outputs_disjoint`,
       `f` |-> `live`, `next` |-> `ricf_event_apply edit_event bb`]
       every_insts_replace_block)) >>
     fs[Abbr `g`]) >>
  mp_tac (BETA_RULE (Q.INST [`f` |-> `live`, `xs` |-> `(ricf_event_apply edit_event bb).bb_instructions`]
      pre_ssa_facts_replace_block)) >>
  impl_tac >- (markerLib.UNABBREV_TAC "g" >> simp[]) >>
  markerLib.UNABBREV_TAC "g" >> simp[] >> metis_tac[]
QED

Triviality ircf_pre_ssa_facts_disjoint:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ircf_transform_function meta fns rma f) /\
  (!v. gas_var (ircf_transform_function meta fns rma f) v ==> gas_var f v) /\
  (EVERY (^invoke_outputs_disjoint) (fn_insts f) ==>
   EVERY (^invoke_outputs_disjoint) (fn_insts (ircf_transform_function meta fns rma f)))
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`extra` |-> `^pre_ssa_extra f`,
      `input_ctx` |-> `input_ctx`] ircf_transform_shape_with)) >>
  impl_tac
  >- (mp_tac (BETA_RULE (Q.INST [`root` |-> `f`] ircf_pre_ssa_extra)) >>
      simp[icf_build_ctx_def]) >>
  strip_tac >> fs[]
QED

Triviality ricf_pre_ssa_facts_disjoint:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  ^pre_ssa_facts out /\
  (!v. gas_var out v ==> gas_var f v) /\
  (EVERY (^invoke_outputs_disjoint) (fn_insts f) ==>
   EVERY (^invoke_outputs_disjoint) (fn_insts out))
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`extra` |-> `^pre_ssa_extra f`,
      `input_ctx` |-> `input_ctx`] ricf_transform_shape_with)) >>
  impl_tac
  >- (mp_tac (BETA_RULE (Q.INST [`root` |-> `f`] ricf_pre_ssa_extra)) >>
      simp[icf_build_ctx_def]) >>
  strip_tac >> fs[]
QED

Theorem ircf_pre_ssa_invoke_disjoint:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f /\
  EVERY (^invoke_outputs_disjoint) (fn_insts f) ==>
  EVERY (^invoke_outputs_disjoint) (fn_insts (ircf_transform_function meta fns rma f))
Proof
  metis_tac[BETA_RULE ircf_pre_ssa_facts_disjoint]
QED

Theorem ricf_pre_ssa_invoke_disjoint:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f /\
  EVERY (^invoke_outputs_disjoint) (fn_insts f) /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  EVERY (^invoke_outputs_disjoint) (fn_insts out)
Proof
  metis_tac[BETA_RULE ricf_pre_ssa_facts_disjoint]
QED

Theorem ircf_pre_ssa_facts_gas:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ircf_transform_function meta fns rma f) /\
  (!v. gas_var (ircf_transform_function meta fns rma f) v ==> gas_var f v)
Proof
  metis_tac[BETA_RULE ircf_pre_ssa_facts_disjoint]
QED

Theorem ricf_pre_ssa_facts_gas:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  ^pre_ssa_facts out /\
  (!v. gas_var out v ==> gas_var f v)
Proof
  metis_tac[BETA_RULE ricf_pre_ssa_facts_disjoint]
QED

Theorem ircf_pre_ssa_facts:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ircf_transform_function meta fns rma f)
Proof
  metis_tac[BETA_RULE ircf_pre_ssa_facts_gas]
QED

Theorem ricf_pre_ssa_facts:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  ^pre_ssa_facts out
Proof
  metis_tac[BETA_RULE ricf_pre_ssa_facts_gas]
QED

val call_arity_origins = ``\f g.
  !j. MEM j (fn_insts g) /\ (j.inst_opcode = INVOKE \/ is_raw_return_opcode j.inst_opcode) ==>
    ?i. MEM i (fn_insts f) /\
      j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
      (j.inst_opcode = INVOKE ==>
        !name args. decode_invoke j = SOME (name,args) ==>
          ?old_args. decode_invoke i = SOME (name,old_args) /\
                     LENGTH args = LENGTH old_args) /\
      (is_raw_return_opcode j.inst_opcode ==>
        raw_return_user_arity j = raw_return_user_arity i)``;

Triviality decode_invoke_map_labels:
  MAP get_label j.inst_operands = MAP get_label i.inst_operands /\
  decode_invoke j = SOME (name,args) ==>
  ?old_args. decode_invoke i = SOME (name,old_args) /\ LENGTH args = LENGTH old_args
Proof
  simp[decode_invoke_def, AllCaseEqs()] >> rpt strip_tac >>
  Cases_on `i.inst_operands` >> gvs[] >> Cases_on `h` >> gvs[get_label_def] >>
  qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o AP_TERM ``LENGTH : string option list -> num``) >>
  simp[]
QED

Triviality call_arity_origins_from_edits:
  no_dret f /\
  (!j. MEM j (fn_insts g) ==>
     ?i. MEM i (fn_insts f) /\ j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs /\
       (j.inst_opcode = i.inst_opcode /\
        MAP get_label j.inst_operands = MAP get_label i.inst_operands \/
        i.inst_opcode = MCOPY /\ j = mk_nop_inst i)) ==>
  ^call_arity_origins f g
Proof
  BETA_TAC >> strip_tac >> gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  qpat_assum `!j. MEM j _ ==> _` drule >> strip_tac
  >- (qexists_tac `i` >> simp[] >> conj_tac
      >- (rpt strip_tac >> drule_all decode_invoke_map_labels >> simp[]) >>
      `i.inst_opcode <> DRET` by fs[no_dret_def] >>
      `LENGTH j.inst_operands = LENGTH i.inst_operands` by
        (qpat_assum `MAP _ _ = MAP _ _`
          (mp_tac o AP_TERM ``LENGTH : string option list -> num``) >> simp[]) >>
      `NULL j.inst_operands = NULL i.inst_operands` by (Cases_on `j.inst_operands` >> Cases_on `i.inst_operands` >> gvs[]) >>
      strip_tac >> fs[is_raw_return_opcode_def] >> gvs[raw_return_user_arity_def]) >>
  gvs[mk_nop_inst_def, is_raw_return_opcode_def]
QED

Theorem ircf_pre_walk_call_arity_origins:
  o1_fn_shape_at ShapeO2 input_ctx f ==>
  ^call_arity_origins f (ircf_transform_function meta fns rma f)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`g` |-> `ircf_transform_function meta fns rma f`] call_arity_origins_from_edits)) >>
  impl_tac >-
    (conj_tac >- fs[o1_fn_shape_at_def] >>
     mp_tac (BETA_RULE (Q.INST [`extra` |-> `K (K T)`, `input_ctx` |-> `input_ctx`]
       ircf_transform_shape_with)) >>
     simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem ricf_pre_walk_call_arity_origins:
  o1_fn_shape_at ShapeO2 input_ctx f /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  ^call_arity_origins f out
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`g` |-> `out`] call_arity_origins_from_edits)) >>
  impl_tac >-
    (conj_tac >- fs[o1_fn_shape_at_def] >>
     mp_tac (BETA_RULE (Q.INST [`extra` |-> `K (K T)`, `input_ctx` |-> `input_ctx`]
       ricf_transform_shape_with)) >>
     simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED
