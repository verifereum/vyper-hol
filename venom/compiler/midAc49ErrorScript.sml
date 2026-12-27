Theory midAc49Error
Ancestors
  passTransformProofs[qualified]
  midAc49LiveEmission midAc49Block midAc49Run acMergeSimulationProofs
  analysisSimDefs assertCombinerDefs acBlockSimulationProofs acMergeRuntimeProofs
  acMergeStepProofs acMergeRuntimeDefs acMergeCursorDefs acBlockTransformProofs acRuntimeInvariantDefs
  acRuntimePhiProofs assertCombinerCorrectness acSupplyProofs
  execEquivParamProps stateEquiv stateEquivProps venomExecProps
  venomExecProofs stateFrame venomState venomExecSemantics venomWf venomWfProps venomInst
  irSupply irSupplyFreshProps acMergeCursorProofs mmWfProofs pred_set
  runInstsProps runInstsExecBlockProps rich_list list

Triviality ac_merge_suffix_error:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ ir_supply_covers_fn supply fn /\
  xs = DROP offset bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> PHI) xs /\
  X = ac_fresh_vars supply fn /\ dfg = dfg_build_function fn /\
  ac_merge_cursor_laws xs dfg cs X su0 shape pending ==>
  !rest n mp su s t e.
    rest = DROP n xs /\ n <= LENGTH xs /\
    ac_merge_live X (ac_merge_runtime fn bb offset) shape pending n mp su s t /\
    run_insts fuel C rest s = Error e ==>
    ?e'. run_insts fuel C (FST (ac_merge_insts cs mp su rest)) t = Error e'
Proof
  strip_tac >> Induct >- simp[run_insts_def] >>
  rpt strip_tac >>
  `n < LENGTH xs` by
    (qpat_x_assum `h::rest = DROP n xs` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >> simp[LENGTH_DROP]) >>
  `EL n xs = h /\ DROP (SUC n) xs = rest` by gvs[DROP_CONS_EL] >>
  `MEM h xs` by metis_tac[EL_MEM] >>
  Cases_on `ac_merge_inst cs mp su h` >>
  rename1 `ac_merge_inst cs mp su h = (mp',pair)` >>
  Cases_on `pair` >>
  rename1 `ac_merge_inst cs mp su h = (mp',out,su')` >>
  `FST (ac_merge_insts cs mp su (h::rest)) =
     out ++ FST (ac_merge_insts cs mp' su' rest)` by
    (simp[Once ac_merge_insts_def] >> Cases_on `ac_merge_insts cs mp' su' rest` >> simp[]) >>
  `state_equiv X s t` by fs[ac_merge_live_def] >>
  `ac_merge_emission_form dfg X h (pending n mp su) (pending (SUC n) mp' su') out` by
    (fs[ac_merge_live_def,ac_merge_cursor_laws_def] >> metis_tac[]) >>
  `lift_result (state_equiv X) (execution_equiv X) (execution_equiv X)
      (step_inst fuel C h s) (step_inst fuel C h t)` by
    (irule step_inst_preserves_R >> simp[state_equiv_execution_equiv_valid_state_rel] >>
     fs[ac_merge_cursor_laws_def,state_equiv_def,execution_equiv_def] >> metis_tac[]) >>
  Cases_on `step_inst fuel C h s` >> fs[run_insts_def]
  >- (rename1 `step_inst fuel C h s = OK u` >>
      `?v. run_insts fuel C out t = OK v /\
        ac_merge_live X (ac_merge_runtime fn bb offset) shape pending (SUC n) mp' su' u v` by
        (mp_tac (Q.INST [`b` |-> `bb`, `C'` |-> `C`, `s'` |-> `u`] ac_live_successful_emission) >>
         Cases_on `step_inst fuel C h t` >> gvs[lift_result_def] >> metis_tac[]) >>
      `SUC n <= LENGTH xs` by decide_tac >>
      qpat_x_assum `!n mp su s t e. _ ==> _` (qspecl_then [`SUC n`,`mp'`,`su'`,`u`,`v`,`e`] mp_tac) >>
      impl_tac >- metis_tac[] >>
      qpat_x_assum `h::rest = DROP n xs` kall_tac >>
      simp[run_insts_append]) >>
  Cases_on `out = [h]`
  >- (qpat_x_assum `h::rest = DROP n xs` kall_tac >>
      Cases_on `step_inst fuel C h t` >> gvs[run_insts_def,lift_result_def]) >>
  `?c q. h.inst_opcode = ASSERT /\ h.inst_operands = [c] /\
        ac_get_iszero_operand dfg {} c = SOME q` by
    (fs[ac_merge_emission_form_def] >> metis_tac[]) >>
  `ac_merge_runtime fn bb offset n s` by fs[ac_merge_live_def] >>
  `n + offset < LENGTH bb.bb_instructions` by
    (`LENGTH xs = LENGTH bb.bb_instructions - offset` by metis_tac[LENGTH_DROP] >> decide_tac) >>
  `EL (n+offset) bb.bb_instructions = h` by metis_tac[EL_DROP] >>
  `?w. eval_operand q s = SOME w /\ eval_operand c s = SOME (bool_to_word (w = 0w))` by
    (irule ac_merge_runtime_query >> metis_tac[]) >>
  `step_inst fuel C h s =
    if w = 0w then OK s else Abort Revert_abort (revert_state (set_returndata [] s))` by
    (irule ac_assert_predicate >> metis_tac[]) >>
  Cases_on `w = 0w` >> gvs[]
QED

Triviality ac_run_block_error:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn su fn /\ ac_cursor_inv fn bb 0 s /\
  ac_transform_block (dfg_build_function fn) su0 bb = (bt,st) /\
  (set st.irs_used_vars DIFF set su0.irs_used_vars) SUBSET ac_fresh_vars su fn /\
  state_equiv (ac_fresh_vars su fn) s t /\
  run_block fuel C bb s = Error e ==>
  ?e'. run_block fuel C bt t = Error e'
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by gvs[ac_cursor_inv_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mmWfProofsTheory.fn_inst_ids_distinct_block,wf_function_def] >>
  `bb_well_formed bt` by metis_tac[ac_transform_block_shape] >>
  drule_all ac_transform_block_phi_boundary >> strip_tac >>
  `!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
       v NOTIN ac_fresh_vars su fn` by
    metis_tac[ac_fresh_vars_original_operand,unitShapeDefsTheory.MEM_fn_insts_blocks_iff,fn_insts_def] >>
  fs[run_block_def] >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- (rename1 `eval_phis s bb.bb_instructions = OK p` >> fs[] >>
      `?q. eval_phis t bb.bb_instructions = OK q /\ state_equiv (ac_fresh_vars su fn) p q` by
        (irule eval_phis_state_equiv >> simp[] >> reverse conj_tac
         >- (qexists `s` >> simp[]) >> simp[EVERY_MEM] >> metis_tac[]) >>
      suspend "suffix") >>
  fs[] >>
  qspecl_then [`t`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[] >>
  `state_equiv (ac_fresh_vars su fn) t s` by metis_tac[state_equiv_sym] >>
  rename1 `eval_phis t bb.bb_instructions = OK q` >>
  mp_tac (Q.SPECL [`t`,`s`,`ac_fresh_vars su fn`,`bb.bb_instructions`,`q`] eval_phis_state_equiv) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Resume ac_run_block_error[suffix]:
  `ac_merge_runtime fn bb (phi_prefix_length bb.bb_instructions) 0 p` by
    (drule_all ac_cursor_inv_phis >> strip_tac >>
     drule eval_phis_preserves_current_bb >> strip_tac >>
     simp[ac_merge_runtime_def] >>
     `p with <|vs_current_bb := bb.bb_label; vs_inst_idx := phi_prefix_length bb.bb_instructions|> =
       p with vs_inst_idx := phi_prefix_length bb.bb_instructions` by
       gvs[ac_cursor_inv_def,venom_state_component_equality] >> metis_tac[]) >>
  qabbrev_tac `off = phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `xs = DROP off bb.bb_instructions` >>
  qabbrev_tac `cs = ac_scan_block (dfg_build_function fn) xs NONE` >>
  qabbrev_tac `shape = ac_merge_static xs cs su0 st` >>
  qabbrev_tac `pending = (ac_merge_pending xs cs : num -> (num # operand) list -> ir_supply -> (num # operand) option)` >>
  `EVERY (\i. i.inst_opcode <> PHI) xs` by
    metis_tac[Abbr `xs`,Abbr `off`,passTransformProofsTheory.ao_main_block_nonphi_suffix] >>
  `!i v. MEM i xs /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==> v NOTIN ac_fresh_vars su fn` by
    (rpt gen_tac >> strip_tac >>
     `MEM i bb.bb_instructions` by metis_tac[MEM_DROP_IMP,Abbr `xs`] >>
     `MEM v (inst_ir_vars i)` by
       fs[inst_ir_vars_def,inst_uses_def,passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
     `MEM v (block_ir_vars bb)` by
       (simp[block_ir_vars_def,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     `MEM v (fn_ir_vars fn)` by
       (simp[fn_ir_vars_def,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     metis_tac[ac_fresh_vars_original_var]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by metis_tac[ALL_DISTINCT_DROP,MAP_DROP,Abbr `xs`] >>
  `ac_merge_cursor_laws xs (dfg_build_function fn) cs (ac_fresh_vars su fn) su0 shape pending` by
    (simp[Abbr `shape`,Abbr `pending`,Abbr `cs`] >> irule ac_merge_cursor_laws_scan >>
     gvs[ir_supply_extends_refl] >> metis_tac[]) >>
  `ac_merge_live (ac_fresh_vars su fn) (ac_merge_runtime fn bb off) shape pending 0 [] su0 p q` by
    fs[ac_merge_live_def,ac_merge_cursor_laws_def] >>

  `off < LENGTH bb.bb_instructions /\ off < LENGTH bt.bb_instructions` by
    metis_tac[phi_prefix_length_lt_wf,Abbr `off`] >>
  `FST (ac_merge_insts cs [] su0 xs) = DROP off bt.bb_instructions` by
    metis_tac[Abbr `cs`,Abbr `xs`,Abbr `off`,pairTheory.FST] >>
  `run_insts fuel C xs p = Error e` by
    metis_tac[exec_block_run_insts_error,Abbr `xs`,Abbr `off`] >>
  mp_tac (Q.INST [`X` |-> `ac_fresh_vars su fn`, `dfg` |-> `dfg_build_function fn`,
    `offset` |-> `off`, `supply` |-> `su`] ac_merge_suffix_error) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`xs`,`0`,`[]`,`su0`,`p`,`q`,`e`] mp_tac) >>
  simp[] >> strip_tac >>
  simp[] >> metis_tac[exec_block_run_insts_error,Abbr `off`]
QED
Finalise ac_run_block_error

Triviality ac_transform_run_error:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn su fn ==>
  !fuel s t e.
    ac_merge_safe_labels fn s /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==> ac_cursor_inv fn bb 0 s) /\
    state_equiv (ac_fresh_vars su fn) s t /\
    run_blocks fuel C fn s = Error e ==>
    ?e'. run_blocks fuel C (FST (ac_transform_function su fn)) t = Error e'
Proof
  strip_tac >> Induct >- simp[run_blocks_def] >>
  rpt strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def,execution_equiv_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`lookup_block t.vs_current_bb (FST (ac_transform_function su fn)).fn_blocks = NONE` by
        (once_rewrite_tac[ac_transform_function_lookup_map] >> metis_tac[optionTheory.OPTION_MAP_DEF]) >>
      once_rewrite_tac[run_blocks_unfold] >> simp[]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `ac_cursor_inv fn bb 0 s` by metis_tac[] >>
  drule ac_transform_function_lookup >>
  disch_then (qspec_then `su` strip_assume_tac) >>
  rename1 `ac_transform_block (dfg_build_function fn) s0 bb = (bt,s1)` >>
  `lookup_block t.vs_current_bb (FST (ac_transform_function su fn)).fn_blocks = SOME bt` by metis_tac[] >>
  qpat_x_assum `run_blocks (SUC fuel) C fn s = Error e` (mp_tac o ONCE_REWRITE_RULE[run_blocks_unfold]) >>
  once_rewrite_tac[run_blocks_unfold] >> simp[] >>
  disch_tac >> Cases_on `run_block fuel C bb s` >> fs[]
  >- (rename1 `run_block fuel C bb s = OK u` >>
      `?v. run_block fuel C bt t = OK v /\ state_equiv (ac_fresh_vars su fn) u v` by
        (drule_all ac_run_block_simulation >>
         disch_then (qspecl_then [`fuel`,`C`] mp_tac) >>
         simp[] >> Cases_on `run_block fuel C bt t` >> simp[lift_result_def]) >>
      `~u.vs_halted /\ ~v.vs_halted` by
        (fs[state_equiv_def,execution_equiv_def,execution_frame_def,venom_state_component_equality,AllCaseEqs()] >> metis_tac[]) >>
      fs[] >>
      qpat_x_assum `!s t e. _ ==> _` (qspecl_then [`u`,`v`,`e`] irule) >> qexistsl_tac [`e`,`u`] >> simp[] >>
      reverse conj_tac >- metis_tac[run_block_preserves_labels,ac_merge_safe_labels_frame] >>
      rpt strip_tac >> irule (cj 1 ac_run_block_successor) >>
      `bb'.bb_label = u.vs_current_bb /\ MEM bb' fn.fn_blocks` by
        metis_tac[lookup_block_MEM,lookup_block_label] >>
      simp[] >> metis_tac[]) >>
  drule_all ac_run_block_error >> strip_tac >> simp[]
QED

Theorem ac_transform_function_error:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn su fn /\ ac_merge_safe_labels fn s /\
  s.vs_inst_idx = 0 /\ fn_entry_label fn = SOME s.vs_current_bb /\
  run_blocks fuel C fn s = Error e ==>
  ?e'. run_blocks fuel C (FST (ac_transform_function su fn)) s = Error e'
Proof
  strip_tac >> irule ac_transform_run_error >>
  simp[state_equiv_refl] >> qexistsl_tac [`e`,`s`] >> simp[state_equiv_refl] >>
  rpt strip_tac >> irule ac_cursor_inv_entry >>
  metis_tac[lookup_block_MEM,lookup_block_label]
QED
