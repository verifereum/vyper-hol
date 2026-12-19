Theory o2ForwardingPreSsa
Ancestors
  o2RowCopyForwarding o2ForwardingMakeSsaInput o2ForwardingRetpc o2ForwardingPreFmp
  o2ForwardingGasShape
  invokeCopyFwdDefiniteAssignment o1PassContract o2PassContract
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs
  venomWf venomInst list option pair

val pre_ssa_facts = ``\f.
  make_ssa_input_ok f /\ pre_fmp_syntax_ok f /\ retpc_shape_ok f /\ opaque_use_ok f``

val pre_ssa_extra = ``\root f ctx.
  ^pre_ssa_facts f /\ ctx.icf_multi_defined = icf_multi_defined_vars f /\
  (!v. gas_var f v ==> gas_var root v)``

val cfg_projection = ``\f. MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks``

val edit_preserves = ``\edit.
  !ctx live pre bb post k xs.
    wf_function live /\ fn_inst_wf live /\
    ctx.icf_dfg = dfg_build_function live /\
    live.fn_blocks = pre ++ [bb] ++ post /\ ^pre_ssa_extra root live ctx /\
    edit ctx live bb (k : num) = SOME xs /\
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

Triviality ircf_pre_ssa_extra:
  ^edit_preserves (\ctx live bb k. ircf_try_forward ctx bb k)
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
  mp_tac (BETA_RULE (Q.INST [`f` |-> `live`] pre_ssa_facts_replace_block)) >>
  impl_tac >- (markerLib.UNABBREV_TAC "g" >> simp[]) >>
  markerLib.UNABBREV_TAC "g" >> simp[] >> metis_tac[]
QED

Triviality ricf_pre_ssa_extra:
  ^edit_preserves (\ctx live bb k.
    OPTION_MAP (\(src,sites).
      ricf_apply_forward bb.bb_instructions k
        (case src of SOME v => Var v | NONE => EL 1 (EL k bb.bb_instructions).inst_operands)
        sites)
      (ricf_try_forward rule ctx live bb k))
Proof
  BETA_TAC >> simp[AllCaseEqs(), PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  PairCases_on `z` >> fs[] >>
  qabbrev_tac `edit_event = <|rfe_ctx := ctx; rfe_rule := rule; rfe_live_fn := live;
    rfe_index := k; rfe_source := z0; rfe_sites := z1|>` >>
  `ricf_event_ok edit_event bb /\ edit_event.rfe_ctx = ctx` by
    simp[Abbr `edit_event`, ricf_event_ok_def] >>
  `edit_event.rfe_ctx.icf_dfg = dfg_build_function live` by simp[] >>
  `ricf_event_apply edit_event bb = bb with bb_instructions :=
    ricf_apply_forward bb.bb_instructions k
      (case z0 of NONE => EL 1 (EL k bb.bb_instructions).inst_operands | SOME v => Var v) z1` by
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
  mp_tac (BETA_RULE (Q.INST [`f` |-> `live`, `xs` |-> `(ricf_event_apply edit_event bb).bb_instructions`]
      pre_ssa_facts_replace_block)) >>
  impl_tac >- (markerLib.UNABBREV_TAC "g" >> simp[]) >>
  markerLib.UNABBREV_TAC "g" >> simp[] >> metis_tac[]
QED

Theorem ircf_pre_ssa_facts_gas:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ircf_transform_function meta fns rma f) /\
  (!v. gas_var (ircf_transform_function meta fns rma f) v ==> gas_var f v)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`extra` |-> `^pre_ssa_extra f`,
      `input_ctx` |-> `input_ctx`] ircf_transform_shape_with)) >>
  impl_tac
  >- (mp_tac (BETA_RULE (Q.INST [`root` |-> `f`] ircf_pre_ssa_extra)) >>
      simp[icf_build_ctx_def]) >>
  strip_tac >> fs[]
QED

Theorem ricf_pre_ssa_facts_gas:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ricf_transform_function rule meta fns rma f) /\
  (!v. gas_var (ricf_transform_function rule meta fns rma f) v ==> gas_var f v)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`extra` |-> `^pre_ssa_extra f`,
      `input_ctx` |-> `input_ctx`] ricf_transform_shape_with)) >>
  impl_tac
  >- (mp_tac (BETA_RULE (Q.INST [`root` |-> `f`] ricf_pre_ssa_extra)) >>
      simp[icf_build_ctx_def]) >>
  strip_tac >> fs[]
QED

Theorem ircf_pre_ssa_facts:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ircf_transform_function meta fns rma f)
Proof
  metis_tac[BETA_RULE ircf_pre_ssa_facts_gas]
QED

Theorem ricf_pre_ssa_facts:
  o1_fn_shape_at ShapeO2 input_ctx f /\ ^pre_ssa_facts f ==>
  ^pre_ssa_facts (ricf_transform_function rule meta fns rma f)
Proof
  metis_tac[BETA_RULE ricf_pre_ssa_facts_gas]
QED
