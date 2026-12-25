Theory fmpPruneSim
Ancestors
  fmpPruneShape gasEvents gasEventsBlockLockstep o2PassContract o2UnitShapeProps paramLayout o1PassLift stateEquiv stateFrame instIdxIndep
  venomExecSemantics venomInst venomState venomWf callLayoutDefs
  unitShapeDefs contextCodegenRel o1PassContract passSimulationDefs
  singleUseExpansionSupplySim venomWfProps venomExecProofs
  words list pred_set lowerDloadOpaqueExecution venomOperandProps
  o1ContractCfgNorm execEquivProps loadElimOccurrence makeSsaCurrentPhiBatchRuntime
Libs
  stepInstBaseLib

(* At a raw block entry a PHI may read a value available at the exit of
   this particular predecessor, even if it is not defined by a strict
   dominator of the destination. *)
Definition fmp_prune_raw_ready_def:
  fmp_prune_raw_ready fn s <=>
    fn_reachable fn s.vs_current_bb /\ strict_dom_vars_defined fn s /\
    ((s.vs_prev_bb = NONE /\ fn_entry_label fn = SOME s.vs_current_bb) \/
     ?pred. MEM pred fn.fn_blocks /\ s.vs_prev_bb = SOME pred.bb_label /\
            fn_cfg_edge fn pred.bb_label s.vs_current_bb /\
            !v. def_available_at fn pred NONE v ==> v IN FDOM s.vs_vars)
End

Theorem fmp_prune_raw_ready_entry:
  wf_function fn /\ fn_entry_state fn s ==> fmp_prune_raw_ready fn s
Proof
  rw[fn_entry_state_def, fmp_prune_raw_ready_def] >>
  simp[fn_reachable_def] >> metis_tac[strict_dom_vars_defined_entry]
QED

Triviality fmp_prune_predecessor_value_defined:
  wf_function fn /\ MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb /\
  EVERY inst_wf b.bb_instructions /\ j < LENGTH b.bb_instructions /\
  is_terminator (EL j b.bb_instructions).inst_opcode /\
  sue_boundary_defined fn b j s /\ def_available_at fn b NONE v ==>
  v IN FDOM s.vs_vars
Proof
  rw[sue_boundary_defined_def, def_available_at_def] >>
  rename1 `fn_dominates fn db.bb_label b.bb_label` >>
  rename1 `MEM di db.bb_instructions` >>
  Cases_on `db.bb_label = b.bb_label`
  >- (`db = b` by metis_tac[same_label_same_block] >> gvs[] >>
      `bb_well_formed b` by metis_tac[wf_function_def] >>
      `j = PRE (LENGTH b.bb_instructions)` by metis_tac[bb_well_formed_def] >>
      `?k. k < LENGTH b.bb_instructions /\ EL k b.bb_instructions = di`
        by metis_tac[MEM_EL] >>
      `inst_wf di` by metis_tac[EVERY_MEM] >>
      `~is_terminator di.inst_opcode` by metis_tac[terminator_no_outputs, MEM] >>
      `k <> j` by (strip_tac >> gvs[]) >>
      `k < j` by decide_tac >> metis_tac[]) >>
  fs[strict_dom_vars_defined_def] >> metis_tac[]
QED

Theorem fmp_prune_raw_ready_exit:
  wf_function fn /\ MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb /\
  EVERY inst_wf b.bb_instructions /\ j < LENGTH b.bb_instructions /\
  i = EL j b.bb_instructions /\ is_terminator i.inst_opcode /\
  sue_boundary_defined fn b j s /\ fn_reachable fn s.vs_current_bb /\
  step_inst fuel ctx i s = OK u /\ ~u.vs_halted ==>
  fmp_prune_raw_ready fn u
Proof
  strip_tac >>
  `bb_well_formed b` by metis_tac[wf_function_def] >>
  drule_all sue_terminator_cfg_edge >> strip_tac >>
  drule_all sue_terminator_domain_mono >> strip_tac >>
  `strict_dom_vars_defined fn u` by (irule sue_boundary_defined_exit >> metis_tac[]) >>
  `u.vs_prev_bb = SOME s.vs_current_bb` by
    (`i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
     metis_tac[step_inst_non_invoke, venomExecPropsTheory.step_inst_base_term_prev_bb]) >>
  simp[fmp_prune_raw_ready_def] >>
  conj_tac >- metis_tac[fn_reachable_step] >>
  qexists_tac `b` >> simp[] >>
  rpt strip_tac >>
  `v IN FDOM s.vs_vars` by (irule fmp_prune_predecessor_value_defined >> metis_tac[]) >>
  metis_tac[SUBSET_DEF]
QED

Triviality fmp_prune_eval_ready_phi:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI /\
  MEM pred fn.fn_blocks /\ s.vs_prev_bb = SOME pred.bb_label /\
  fn_cfg_edge fn pred.bb_label b.bb_label /\
  (!v. def_available_at fn pred NONE v ==> v IN FDOM s.vs_vars) ==>
  ?out w. eval_one_phi s i = SOME (out,w)
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `LENGTH i.inst_outputs = 1` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  gvs[LENGTH_EQ_1] >>
  `phi_edge_uses_wf fn b i` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  `?v. MEM (pred.bb_label,v) (phi_pairs i.inst_operands)` by
    (qpat_assum `phi_edge_uses_wf fn b i`
       (mp_tac o Q.SPEC `pred.bb_label` o cj 3 o
         REWRITE_RULE [phi_edge_uses_wf_def]) >>
     simp[pairTheory.EXISTS_PROD]) >>
  `?v. resolve_phi pred.bb_label i.inst_operands = SOME (Var v)` by
    metis_tac[phi_pairs_resolve_phi_some, resolve_phi_well_formed,
              phi_edge_uses_wf_def] >>
  rename1 `resolve_phi _ _ = SOME (Var selected)` >>
  `def_available_at fn pred NONE selected` by
    (drule_all resolved_phi_input_available >> strip_tac >>
     metis_tac[same_label_same_block]) >>
  `selected IN FDOM s.vs_vars` by metis_tac[] >>
  simp[eval_one_phi_def, eval_operand_def, lookup_var_def,
       finite_mapTheory.FLOOKUP_DEF]
QED

Triviality fmp_prune_shape_fields:
  o1_fn_shape_at shape ctx fn ==>
  wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn /\
  first_block_no_phi fn /\ no_dret fn
Proof
  Cases_on `shape` >> simp[o1_fn_shape_at_def, o1_fn_shape_def]
QED

Theorem fmp_prune_ready_phis_at:
  o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ fmp_prune_raw_ready fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b ==>
  ?u. eval_phis s b.bb_instructions = OK u
Proof
  strip_tac >> drule fmp_prune_shape_fields >> strip_tac >>
  qpat_x_assum `fmp_prune_raw_ready _ _` mp_tac >> rw[fmp_prune_raw_ready_def]
  >- (`b = HD fn.fn_blocks` by
        (Cases_on `fn.fn_blocks` >>
         gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm]) >>
      qexists_tac `s` >> gvs[first_block_no_phi_def, eval_phis_no_phis]) >>
  `MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  irule makeSsaCurrentPhiBatchRuntimeTheory.current_phi_batch_success_all >>
  rpt strip_tac >> simp[optionTheory.IS_SOME_EXISTS, pairTheory.EXISTS_PROD] >>
  irule fmp_prune_eval_ready_phi >> metis_tac[]
QED

Theorem fmp_prune_ready_phis:
  o1_fn_shape ctx fn /\ wf_ssa fn /\ fmp_prune_raw_ready fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b ==>
  ?u. eval_phis s b.bb_instructions = OK u
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_ready_phis_at))
QED

Definition fmp_prune_normalize_def:
  fmp_prune_normalize (s:venom_state) =
    s with <| vs_params := []; vs_return_pc_token := 0w |>
End

(* The parameter vector includes the final return token. Compare the
   prefix read as data, and cover the extra hidden FMP slot when present. *)
Definition fmp_prune_params_rel_def:
  fmp_prune_params_rel fn fn' (s:venom_state) (t:venom_state) <=>
    let n = LENGTH (fn_user_param_insts fn) in
    let ns = n + if IS_SOME (fn_hidden_fmp_param fn) then 1 else 0 in
    let nt = n + if IS_SOME (fn_hidden_fmp_param fn') then 1 else 0 in
    ns <= LENGTH s.vs_params /\ nt <= LENGTH t.vs_params /\
    TAKE nt s.vs_params = TAKE nt t.vs_params
End

(* Block and predecessor agree. The indices are related separately by
   fmp_prune_index at the source block. Opaque variables may differ in
   value, but must be defined on both sides or on neither side. *)
Definition fmp_prune_step_rel_def:
  fmp_prune_step_rel fn ignored s t <=>
    execution_frame (fmp_prune_normalize s) =
      execution_frame (fmp_prune_normalize t) /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    !v. v NOTIN ignored ==>
      (if retpc_var fn v then
         (lookup_var v s = NONE <=> lookup_var v t = NONE)
       else lookup_var v s = lookup_var v t)
End

(* The keep and edit maps use the common block position, not the label.
   The projection stores only static facts about instructions. *)
Definition fmp_prune_layout_def:
  fmp_prune_layout fn fn' D keep edit <=>
    LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\
    !q. q < LENGTH fn.fn_blocks ==>
      let b = EL q fn.fn_blocks in
      let b' = EL q fn'.fn_blocks in
        b'.bb_label = b.bb_label /\
        b'.bb_instructions = MAP (edit q) (FILTER (keep q) b.bb_instructions) /\
        !i. MEM i b.bb_instructions ==>
          (edit q i).inst_opcode = i.inst_opcode /\
          (edit q i).inst_id = i.inst_id /\
          (edit q i).inst_outputs = i.inst_outputs /\
          (i.inst_opcode <> RETPC_PARAM ==> edit q i = i) /\
          (keep q i ==> !v. MEM (Var v) i.inst_operands ==> v NOTIN D) /\
          (~keep q i ==> !v. MEM v i.inst_outputs ==> v IN D) /\
          (is_terminator i.inst_opcode ==> keep q i)
End

Triviality fmp_prune_layout_at:
  fmp_prune_layout fn fn' D keep edit /\ q < LENGTH fn.fn_blocks /\
  b = EL q fn.fn_blocks ==>
  LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\
  (EL q fn'.fn_blocks).bb_label = b.bb_label /\
  (EL q fn'.fn_blocks).bb_instructions =
    MAP (edit q) (FILTER (keep q) b.bb_instructions) /\
  !i. MEM i b.bb_instructions ==>
    (edit q i).inst_opcode = i.inst_opcode /\
    (edit q i).inst_id = i.inst_id /\
    (edit q i).inst_outputs = i.inst_outputs /\
    (i.inst_opcode <> RETPC_PARAM ==> edit q i = i) /\
    (keep q i ==> !v. MEM (Var v) i.inst_operands ==> v NOTIN D) /\
    (~keep q i ==> !v. MEM v i.inst_outputs ==> v IN D) /\
    (is_terminator i.inst_opcode ==> keep q i)
Proof
  pure_rewrite_tac[fmp_prune_layout_def, LET_THM] >> strip_tac >>
  qpat_x_assum `b = EL q fn.fn_blocks` SUBST_ALL_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  first_x_assum (qspec_then `q` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> BETA_TAC >> disch_then ACCEPT_TAC
QED

(* These rules apply before either side advances its instruction index.
   PHIs are evaluated separately at block entry. *)
Definition fmp_prune_block_steps_def:
  fmp_prune_block_steps fn fn' D keep edit <=>
    !fuel ctx q j s t.
      let b = EL q fn.fn_blocks in
      let i = EL j b.bb_instructions in
      q < LENGTH fn.fn_blocks /\ j < LENGTH b.bb_instructions /\
      i.inst_opcode <> PHI /\ b.bb_label = s.vs_current_bb /\
      sue_boundary_defined fn b j s /\
      fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
      if keep q i then
        lift_result
          (\s' t'. fmp_prune_step_rel fn D s' t' /\
                   s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
          (\s' t'. execution_frame (fmp_prune_normalize s') =
                   execution_frame (fmp_prune_normalize t'))
          (\s' t'. execution_frame (fmp_prune_normalize s') =
                   execution_frame (fmp_prune_normalize t'))
          (step_inst fuel ctx i s) (step_inst fuel ctx (edit q i) t)
      else
        ~is_terminator i.inst_opcode /\
        ?s'. step_inst fuel ctx i s = OK s' /\
             s'.vs_params = s.vs_params /\ fmp_prune_step_rel fn D s' t
End

Theorem fmp_prune_project_index:
  fmp_prune_layout fn fn' D keep edit /\ q < LENGTH fn.fn_blocks /\
  b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  j < LENGTH b.bb_instructions ==>
  if keep q (EL j b.bb_instructions) then
    LENGTH (FILTER (keep q) (TAKE j b.bb_instructions)) < LENGTH b'.bb_instructions /\
    EL (LENGTH (FILTER (keep q) (TAKE j b.bb_instructions))) b'.bb_instructions =
      edit q (EL j b.bb_instructions) /\
    LENGTH (FILTER (keep q) (TAKE (SUC j) b.bb_instructions)) =
      SUC (LENGTH (FILTER (keep q) (TAKE j b.bb_instructions)))
  else LENGTH (FILTER (keep q) (TAKE (SUC j) b.bb_instructions)) =
       LENGTH (FILTER (keep q) (TAKE j b.bb_instructions))
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `fmp_prune_layout _ _ _ _ _` mp_tac >>
  simp[fmp_prune_layout_def] >> strip_tac >>
  first_x_assum (qspec_then `q` mp_tac) >> simp[] >> strip_tac >>
  gvs[] >>
  Cases_on `keep q (EL j (EL q fn.fn_blocks).bb_instructions)` >>
  simp[EL_MAP, passSharedPropsTheory.filter_take_lt,
       passSharedPropsTheory.filter_take_el, passSharedPropsTheory.filter_take_keep,
       passSharedPropsTheory.filter_take_nop]
QED

Triviality fmp_prune_delete_layout:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
  fmp_prune_dead_chain fn root = SOME removed ==>
  fmp_prune_layout fn fn' (set (fmp_prune_chain_vars fn root))
    (\q. fmp_prune_keep (q = 0) param removed)
    (\q. fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn)))
Proof
  strip_tac >> drule_then strip_assume_tac fmp_prune_delete_block_positions >>
  drule_then strip_assume_tac fmp_prune_dead_outputs >>
  simp[fmp_prune_layout_def, fmp_prune_kept_block_def] >>
  metis_tac[fmp_prune_kept_read_outside_chain, fmp_prune_keep_output,
            fmp_prune_terminator_kept, EL_MEM]
QED

Triviality fmp_prune_param_insts_bound:
  !xs k i idx. param_insts_from k xs /\ MEM i xs /\ i.inst_operands = [Lit idx] ==>
  w2n idx < k + LENGTH xs
Proof
  Induct >> simp[param_insts_from_def, param_inst_at_def] >> rpt strip_tac
  >- (gvs[] >> `k MOD dimword (:256) <= k` by simp[arithmeticTheory.MOD_LESS_EQ] >>
      decide_tac) >>
  first_x_assum drule_all >> decide_tac
QED

Triviality fmp_prune_no_data_slot:
  no_param_insts xs /\ MEM i.inst_opcode [PARAM; FMP_PARAM] ==> ~MEM i xs
Proof
  simp[no_param_insts_def, EVERY_MEM, is_param_opcode_iff, MEM] >> metis_tac[]
QED

Theorem fmp_prune_find_filter:
  !xs. FIND (\i. i.inst_opcode = FMP_PARAM)
    (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
    FIND (\i. i.inst_opcode = FMP_PARAM) xs
Proof
  Induct >> rw[FIND_thm, FILTER, is_param_opcode_iff] >> fs[is_param_opcode_iff]
QED

Triviality fmp_prune_canonical_slot:
  param_layout_ok fn /\ q < LENGTH fn.fn_blocks /\
  MEM i (EL q fn.fn_blocks).bb_instructions /\
  MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] ==>
  (i.inst_opcode = PARAM ==> w2n idx < LENGTH (fn_user_param_insts fn)) /\
  (i.inst_opcode = FMP_PARAM ==>
     q = 0 /\ fn_hidden_fmp_param fn = SOME i /\
     w2n idx <= LENGTH (fn_user_param_insts fn))
Proof
  strip_tac >> Cases_on `fn.fn_blocks`
  >- fs[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >>
  qpat_x_assum `param_layout_ok fn` mp_tac >>
  asm_simp_tac (srw_ss()) [param_layout_ok_def] >> strip_tac >>
  drule canonical_entry_params_from_sound >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  rename1 `no_param_insts tail_insts` >>
  `FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions =
     users ++ fmp ++ retpc ++ tail_insts` by metis_tac[] >>
  `(\i. i.inst_opcode = PARAM /\ is_param_opcode i.inst_opcode) =
    (\i. i.inst_opcode = PARAM)` by
    (simp[FUN_EQ_THM, is_param_opcode_iff] >> metis_tac[]) >>
  `fn_user_param_insts fn = users /\ OPTION_TO_LIST (fn_hidden_fmp_param fn) = fmp` by
    (mp_tac (Q.SPECL [`FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions`,
                      `users`, `fmp`, `retpc`, `tail_insts`] canonical_phase_queries) >>
     impl_tac >- simp[] >>
     simp[fn_user_param_insts_def, fn_hidden_fmp_param_def, fn_entry_insts_def,
          entry_block_def, rich_listTheory.FILTER_FILTER, fmp_prune_find_filter]) >>
  Cases_on `q`
  >- (`MEM i (FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions)` by
        fs[MEM_FILTER, is_param_opcode_iff] >>
      `MEM i (users ++ fmp ++ retpc ++ tail_insts)` by metis_tac[] >>
      `~MEM i tail_insts` by (irule fmp_prune_no_data_slot >> simp[]) >>
      `~MEM i retpc` by
        (qpat_x_assum `retpc = [] \/ _` strip_assume_tac >> simp[MEM] >>
         strip_tac >> gvs[MEM]) >>
      `MEM i users \/ MEM i fmp` by
        (qpat_x_assum `MEM i (_ ++ _ ++ _ ++ _)` mp_tac >>
         pure_rewrite_tac[MEM_APPEND] >> metis_tac[]) >>
      qpat_x_assum `param_insts_from 0 _`
        (strip_assume_tac o SIMP_RULE std_ss [param_insts_from_append,
                                             arithmeticTheory.ADD_CLAUSES])
      >- (`i.inst_opcode = PARAM` by
            (qpat_assum `EVERY _ users`
               (qspec_then `i` mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >> simp[]) >>
          drule_all fmp_prune_param_insts_bound >> simp[]) >>
      Cases_on `i.inst_opcode = PARAM`
      >- (qpat_x_assum `fmp = [] \/ _` strip_assume_tac >> gvs[MEM]) >>
      `fmp = [i]` by (qpat_x_assum `fmp = [] \/ _` strip_assume_tac >> gvs[MEM]) >>
      Cases_on `fn_hidden_fmp_param fn` >>
      gvs[OPTION_TO_LIST_def, param_insts_from_def, param_inst_at_def,
          arithmeticTheory.MOD_LESS_EQ]) >>
  `MEM (EL n rest) rest` by fs[EL_MEM] >>
  `MEM i (EL n rest).bb_instructions` by fs[] >>
  `no_param_insts (EL n rest).bb_instructions` by fs[EVERY_MEM] >>
  drule_all fmp_prune_no_data_slot >> simp[]
QED

Triviality fmp_prune_take_agree:
  k < n /\ TAKE n xs = TAKE n ys ==> EL k xs = EL k ys
Proof
  metis_tac[EL_TAKE]
QED

Triviality fmp_prune_data_slots:
  param_layout_ok fn /\
  (!i. fn_hidden_fmp_param fn = SOME i /\ keep 0 i ==> fn' = fn) ==>
  !q i idx s t.
    q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
    MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] /\
    fmp_prune_params_rel fn fn' s t ==>
    w2n idx < LENGTH s.vs_params /\
    (keep q i ==> w2n idx < LENGTH t.vs_params /\
                  EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac fmp_prune_canonical_slot >>
  qpat_x_assum `fmp_prune_params_rel _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [fmp_prune_params_rel_def, LET_THM]) >>
  qabbrev_tac `nusers = LENGTH (fn_user_param_insts fn)` >>
  qpat_x_assum `MEM _ [PARAM; FMP_PARAM]`
    (strip_assume_tac o SIMP_RULE bool_ss [MEM])
  >- (Cases_on `IS_SOME (fn_hidden_fmp_param fn)` >>
      Cases_on `IS_SOME (fn_hidden_fmp_param fn')` >> fs[] >>
      strip_tac >> irule fmp_prune_take_agree >>
      goal_assum (drule_at Any) >> decide_tac) >>
  gvs[] >> strip_tac >>
  `fn' = fn` by simp[] >> gvs[] >>
  irule fmp_prune_take_agree >> goal_assum (drule_at Any) >> decide_tac
QED

Theorem fmp_prune_function_layout_at:
  fmp_prune_function fn = SOME fn' /\ wf_function fn /\ param_layout_ok fn ==>
  ?D keep edit.
    fmp_prune_layout fn fn' D keep edit /\ wf_function fn' /\
    fn_entry_label fn' = fn_entry_label fn /\
    ((fn' = fn /\ D = {} /\ keep = (\q i. T) /\ edit = (\q. I)) \/
     ?param root removed.
       fn_hidden_fmp_param fn = SOME param /\
       param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
       fmp_prune_dead_chain fn root = SOME removed /\
       D = set (fmp_prune_chain_vars fn root) /\
       keep = (\q. fmp_prune_keep (q = 0) param removed) /\
       edit = (\q. fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))) /\
       (!q. q < LENGTH fn.fn_blocks ==>
         EL q fn'.fn_blocks =
           fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn))
             param removed (EL q fn.fn_blocks))) /\
    (!q i idx s t.
       q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
       MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] /\
       fmp_prune_params_rel fn fn' s t ==>
       w2n idx < LENGTH s.vs_params /\
       (keep q i ==> w2n idx < LENGTH t.vs_params /\
                     EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params))
Proof
  strip_tac >> drule_then strip_assume_tac fmp_prune_function_cases
  >- (gvs[] >> qexistsl_tac [`{}`, `\q i. T`, `\q. I`] >>
      simp[fmp_prune_layout_def] >>
      mp_tac (Q.INST [`fn'` |-> `fn`, `keep` |-> `\q i. T`] fmp_prune_data_slots) >>
      simp[]) >>
  `fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks` by simp[] >>
  drule_then strip_assume_tac fmp_prune_delete_block_positions >>
  drule_then strip_assume_tac fmp_prune_dead_outputs >>
  drule_all_then strip_assume_tac fmp_prune_delete_geometry >>
  qexistsl_tac [`set (fmp_prune_chain_vars fn root)`,
                `\q. fmp_prune_keep (q = 0) param removed`,
                `\q. fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))`] >>
  simp[] >> conj_tac >- (irule fmp_prune_delete_layout >> metis_tac[]) >>
  mp_tac (Q.INST [`keep` |-> `\q. fmp_prune_keep (q = 0) param removed`]
    fmp_prune_data_slots) >> simp[fmp_prune_keep_def]
QED

Theorem fmp_prune_function_layout:
  fmp_prune_function fn = SOME fn' /\ wf_function fn /\ canonical_param_prefix fn ==>
  ?D keep edit.
    fmp_prune_layout fn fn' D keep edit /\ wf_function fn' /\
    fn_entry_label fn' = fn_entry_label fn /\
    ((fn' = fn /\ D = {} /\ keep = (\q i. T) /\ edit = (\q. I)) \/
     ?param root removed.
       fn_hidden_fmp_param fn = SOME param /\
       param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
       fmp_prune_dead_chain fn root = SOME removed /\
       D = set (fmp_prune_chain_vars fn root) /\
       keep = (\q. fmp_prune_keep (q = 0) param removed) /\
       edit = (\q. fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))) /\
       (!q. q < LENGTH fn.fn_blocks ==>
         EL q fn'.fn_blocks =
           fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn))
             param removed (EL q fn.fn_blocks))) /\
    (!q i idx s t.
       q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
       MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] /\
       fmp_prune_params_rel fn fn' s t ==>
       w2n idx < LENGTH s.vs_params /\
       (keep q i ==> w2n idx < LENGTH t.vs_params /\
                     EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params))
Proof
  strip_tac >> drule_then assume_tac canonical_param_prefix_param_layout_ok >>
  mp_tac fmp_prune_function_layout_at >> asm_rewrite_tac[]
QED

Triviality fmp_prune_rfp_keep_endpoints:
  revert_forward_pair b j k /\ param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed ==>
  j < LENGTH b.bb_instructions /\ k < LENGTH b.bb_instructions /\
  fmp_prune_keep first param removed (EL j b.bb_instructions) /\
  fmp_prune_keep first param removed (EL k b.bb_instructions)
Proof
  strip_tac >>
  drule_then strip_assume_tac lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >>
  gvs[rich_listTheory.EL_APPEND, DECIDE ``(p + SUC m) - p = SUC m``,
      DECIDE ``SUC m - (m + 1) = 0``] >>
  conj_tac >> irule fmp_prune_keep_other_opcode >> simp[]
QED

Triviality fmp_prune_delete_revert_forward_at:
  fmp_prune_dead_chain fn root = SOME removed /\
  param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
  MEM b fn.fn_blocks /\ bb_well_formed b /\ pseudos_prefix b /\
  j < LENGTH b.bb_instructions /\
  fmp_prune_keep first param removed (EL j b.bb_instructions) ==>
  (revert_forward_at b j <=>
   revert_forward_at (fmp_prune_kept_block first n param removed b)
     (fmp_prune_index first param removed b.bb_instructions j))
Proof
  strip_tac >>
  qabbrev_tac `b' = fmp_prune_kept_block first n param removed b` >>
  qabbrev_tac `r = fmp_prune_index first param removed b.bb_instructions` >>
  `!k. k < LENGTH b.bb_instructions /\
       fmp_prune_keep first param removed (EL k b.bb_instructions) ==>
       (revert_forward_pair b' (r j) (r k) <=> revert_forward_pair b j k) /\
       (revert_forward_pair b' (r k) (r j) <=> revert_forward_pair b k j)` by
    (simp[Abbr `b'`, Abbr `r`] >> metis_tac[fmp_prune_rfp_index]) >>
  drule_then strip_assume_tac fmp_prune_dead_outputs >>
  simp[revert_forward_at_def] >> eq_tac >> strip_tac
  >- (rename1 `revert_forward_pair b j k` >>
      qexists_tac `r k` >> metis_tac[fmp_prune_rfp_keep_endpoints])
  >- (rename1 `revert_forward_pair b k j` >>
      qexists_tac `r k` >> metis_tac[fmp_prune_rfp_keep_endpoints]) >>
  `?k. k < LENGTH b.bb_instructions /\
       fmp_prune_keep first param removed (EL k b.bb_instructions) /\
       r k = j'` by
    (`j' < LENGTH b'.bb_instructions` by
       (fs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()]) >>
     fs[Abbr `b'`, Abbr `r`, fmp_prune_kept_block_def, fmp_prune_index_def] >>
     qabbrev_tac `P = fmp_prune_keep first param removed` >>
     qabbrev_tac `xs = b.bb_instructions` >>
     qabbrev_tac `selected = EL j' (FILTER P xs)` >>
     `FILTER P xs = TAKE j' (FILTER P xs) ++
                   selected :: DROP (SUC j') (FILTER P xs)` by
       metis_tac[Abbr `selected`, TAKE_DROP, rich_listTheory.DROP_CONS_EL] >>
     pop_assum (strip_assume_tac o REWRITE_RULE [FILTER_EQ_APPEND, FILTER_EQ_CONS]) >>
     rename1 `xs = pre ++ rest` >> rename1 `rest = skipped ++ [selected] ++ tail` >>
     `LENGTH (TAKE j' (FILTER P xs)) = j'` by (irule LENGTH_TAKE >> decide_tac) >>
     `LENGTH (FILTER P pre) = j'` by metis_tac[] >>
     `xs = (pre ++ skipped) ++ selected :: tail` by
       metis_tac[APPEND_ASSOC, APPEND] >>
     qexists_tac `LENGTH (pre ++ skipped)` >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >>
     map_every (fn tm => qpat_assum tm mp_tac)
       [`P selected`, `FILTER P skipped = []`, `LENGTH (FILTER P pre) = j'`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[rich_listTheory.EL_LENGTH_APPEND, rich_listTheory.TAKE_LENGTH_APPEND,
          FILTER_APPEND_DISTRIB]) >>
  metis_tac[]
QED

Theorem fmp_prune_layout_revert_forward:
  wf_function fn /\ fn_pseudos_prefix fn /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  s.vs_current_bb = t.vs_current_bb /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
  s.vs_inst_idx < LENGTH b.bb_instructions /\
  keep q (EL s.vs_inst_idx b.bb_instructions) /\
  t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE s.vs_inst_idx b.bb_instructions)) /\
  ((fn' = fn /\ keep = (\q i. T)) \/
   ?param root removed.
     param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
     fmp_prune_dead_chain fn root = SOME removed /\
     keep = (\q. fmp_prune_keep (q = 0) param removed) /\
     b' = fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn)) param removed b) ==>
  (in_revert_forward fn s <=> in_revert_forward fn' t)
Proof
  strip_tac >> simp[in_revert_forward_def]
  >- gvs[LENGTH_TAKE] >>
  `MEM b fn.fn_blocks` by fs[EL_MEM] >>
  `bb_well_formed b /\ pseudos_prefix b` by metis_tac[wf_function_def, fn_pseudos_prefix_def] >>
  gvs[] >>
  qpat_assum `fmp_prune_kept_block _ _ _ _ _ = EL _ _` (rewrite_tac o single o SYM) >>
  irule (REWRITE_RULE [fmp_prune_index_def] fmp_prune_delete_revert_forward_at) >>
  simp[] >> metis_tac[]
QED

Triviality fmp_prune_setup_callee:
  execution_frame (fmp_prune_normalize s) =
  execution_frame (fmp_prune_normalize t) ==>
  setup_callee fn args s = setup_callee fn args t
Proof
  strip_tac >>
  `setup_callee fn args (fmp_prune_normalize s) =
   setup_callee fn args (fmp_prune_normalize t)` by
    metis_tac[setup_callee_execution_frame] >>
  pop_assum mp_tac >> simp[setup_callee_def, fmp_prune_normalize_def]
QED

Triviality fmp_prune_eval_operand:
  fmp_prune_step_rel fn ignored s t /\
  (!v. op = Var v ==> v NOTIN ignored /\ ~retpc_var fn v) ==>
  eval_operand op s = eval_operand op t
Proof
  Cases_on `op` >> simp[eval_operand_def, fmp_prune_step_rel_def] >>
  rpt strip_tac
  >- metis_tac[] >>
  fs[fmp_prune_normalize_def]
QED

Triviality fmp_prune_eval_operands:
  !ops. fmp_prune_step_rel fn ignored s t /\
    (!v. MEM (Var v) ops ==> v NOTIN ignored /\ ~retpc_var fn v) ==>
    eval_operands ops s = eval_operands ops t
Proof
  rpt strip_tac >> irule venomStateTheory.eval_operands_agree >>
  rpt strip_tac >> irule fmp_prune_eval_operand >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

(* Result mapping commutes with the operand envelopes. Push the map down to
   the result constructors rather than splitting on every operand. *)
Triviality fmp_prune_map_envelope:
  (exec_result_map f (list_CASE xs z k) =
   list_CASE xs (exec_result_map f z) (\h t. exec_result_map f (k h t))) /\
  (exec_result_map f (option_CASE opt z g) =
   option_CASE opt (exec_result_map f z) (\x. exec_result_map f (g x))) /\
  (exec_result_map f (pair_CASE p j) =
   pair_CASE p (\a b. exec_result_map f (j a b))) /\
  (exec_result_map f (operand_CASE op l v lab) =
   operand_CASE op (\x. exec_result_map f (l x))
                   (\x. exec_result_map f (v x))
                   (\x. exec_result_map f (lab x))) /\
  (exec_result_map f (if c then r else r') =
   if c then exec_result_map f r else exec_result_map f r')
Proof
  rpt conj_tac
  >- (Cases_on `xs` >> simp[])
  >- (Cases_on `opt` >> simp[])
  >- (Cases_on `p` >> simp[])
  >- (Cases_on `op` >> simp[])
  >> Cases_on `c` >> simp[]
QED

Triviality fmp_prune_eval_operand_param_update:
  eval_operand op (s with <| vs_params := ps; vs_return_pc_token := rt |>) =
  eval_operand op s
Proof
  irule passSharedFrameTheory.eval_operand_agree >> simp[lookup_var_def]
QED

Triviality fmp_prune_eval_operands_param_update:
  !ops. eval_operands ops (s with <| vs_params := ps; vs_return_pc_token := rt |>) =
        eval_operands ops s
Proof
  gen_tac >> irule venomStateTheory.eval_operands_agree >>
  simp[fmp_prune_eval_operand_param_update]
QED

(* Expand record operations, but not the payloads they read/write. *)
val prune_restore_ss = pure_ss ++ boolSimps.BOOL_ss ++ rewrites
  [fmp_prune_map_envelope, exec_result_map_def, LET_THM,
   list_case_def, optionTheory.option_case_def, pairTheory.pair_case_thm,
   operand_case_def, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND,
   venom_state_accfupds, venom_state_fupdcanon, venom_state_fupdfupds,
   venom_state_fupdfupds_comp, combinTheory.K_THM, combinTheory.o_DEF,
   fmp_prune_eval_operand_param_update, fmp_prune_eval_operands_param_update,
   update_var_def, jump_to_def, halt_state_def, revert_state_def, set_returndata_def];

Triviality fmp_prune_request_param_update:
  (venom_call_request (s with <| vs_params := ps; vs_return_pc_token := rt |>)
      addr value ao az staticflag = venom_call_request s addr value ao az staticflag) /\
  (venom_create_request (s with <| vs_params := ps; vs_return_pc_token := rt |>)
      value off sz salt = venom_create_request s value off sz salt)
Proof
  simp_tac prune_restore_ss
    [venomCallOracleDefsTheory.venom_call_request_def,
     venomCallOracleDefsTheory.venom_create_request_def, read_memory_def]
QED

Triviality fmp_prune_consume_param_update:
  (consume_call_outcome rq ro rz (s with <| vs_params := ps; vs_return_pc_token := rt |>) =
     (FST (consume_call_outcome rq ro rz s),
      SND (consume_call_outcome rq ro rz s) with <| vs_params := ps; vs_return_pc_token := rt |>)) /\
  (consume_create_outcome rq (s with <| vs_params := ps; vs_return_pc_token := rt |>) =
     (FST (consume_create_outcome rq s),
      SND (consume_create_outcome rq s) with <| vs_params := ps; vs_return_pc_token := rt |>))
Proof
  simp_tac prune_restore_ss
    [venomCallOracleDefsTheory.consume_call_outcome_eq,
     venomCallOracleDefsTheory.consume_create_outcome_eq, write_memory_with_expansion_def]
QED

Triviality fmp_prune_external_param_update:
  (exec_ext_call i (s with <| vs_params := ps; vs_return_pc_token := rt |>)
      gas addr value ao az ro rz staticflag =
   exec_result_map (\u. u with <| vs_params := ps; vs_return_pc_token := rt |>)
     (exec_ext_call i s gas addr value ao az ro rz staticflag)) /\
  (exec_delegatecall i (s with <| vs_params := ps; vs_return_pc_token := rt |>)
      gas addr ao az ro rz =
   exec_result_map (\u. u with <| vs_params := ps; vs_return_pc_token := rt |>)
     (exec_delegatecall i s gas addr ao az ro rz)) /\
  (exec_create i (s with <| vs_params := ps; vs_return_pc_token := rt |>)
      value off sz salt =
   exec_result_map (\u. u with <| vs_params := ps; vs_return_pc_token := rt |>)
     (exec_create i s value off sz salt))
Proof
  simp_tac prune_restore_ss
    [exec_ext_call_def, exec_delegatecall_def, exec_create_def,
     fmp_prune_request_param_update, fmp_prune_consume_param_update,
     pairTheory.ELIM_UNCURRY]
QED

Triviality fmp_prune_base_param_update:
  !i s ps rt.
  ~MEM i.inst_opcode [PARAM; FMP_PARAM; RETPC_PARAM; PHI; ASSIGN;
                      RET; RETFMP; DRET; INVOKE] ==>
  step_inst_base i (s with <| vs_params := ps; vs_return_pc_token := rt |>) =
    exec_result_map (\u. u with <| vs_params := ps; vs_return_pc_token := rt |>)
      (step_inst_base i s)
Proof
  rpt gen_tac >> Cases_on `i.inst_opcode` >> simp[MEM] >>
  qpat_assum `i.inst_opcode = _` (fn eq =>
    PURE_ONCE_REWRITE_TAC
      [MATCH_MP (stepInstBaseLib.opcode_clause (rhs (concl eq))) eq]) >>
  simp_tac prune_restore_ss
    [exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read0_def,
     exec_read1_def, exec_write2_def, exec_gas_def, exec_alloca_def,
     mload_def, mstore_def, mstore8_def, mcopy_def, istore_def,
     sload_def, tload_def, sstore_def, tstore_def, write_memory_with_expansion_def,
     contract_storage_def, contract_transient_def, fmp_prune_external_param_update]
QED

Theorem fmp_prune_base_restore:
  ~MEM i.inst_opcode [PARAM; FMP_PARAM; RETPC_PARAM; PHI; ASSIGN;
                      RET; RETFMP; DRET; INVOKE] ==>
  step_inst_base i s =
    exec_result_map (\u. u with <| vs_params := s.vs_params;
                                  vs_return_pc_token := s.vs_return_pc_token |>)
      (step_inst_base i (fmp_prune_normalize s))
Proof
  strip_tac >>
  qspecl_then [`i`, `fmp_prune_normalize s`, `s.vs_params`, `s.vs_return_pc_token`]
    mp_tac fmp_prune_base_param_update >>
  simp[fmp_prune_normalize_def, venom_state_fupdselfid]
QED

Triviality fmp_prune_update_ignored:
  fmp_prune_step_rel fn D s t /\ out IN D ==>
  fmp_prune_step_rel fn D (update_var out x s) t
Proof
  simp[fmp_prune_step_rel_def, fmp_prune_normalize_def, update_var_def,
       lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem fmp_prune_skip_step_at:
  fn_shape_ok_at shape fn /\ fmp_prune_dead_chain fn root = SOME removed /\
  param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
  MEM i (fn_insts fn) /\ inst_wf i /\
  ~fmp_prune_keep first param removed i /\ i.inst_opcode <> PHI /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v s <> NONE) /\
  (!idx. i.inst_opcode = FMP_PARAM /\ i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params) /\
  fmp_prune_step_rel fn (set (fmp_prune_chain_vars fn root)) s t ==>
  ~is_terminator i.inst_opcode /\
  ?s'. step_inst fuel ctx i s = OK s' /\
       s'.vs_params = s.vs_params /\
       fmp_prune_step_rel fn (set (fmp_prune_chain_vars fn root)) s' t
Proof
  strip_tac >>
  drule_then strip_assume_tac fmp_prune_dead_outputs >>
  `!v. MEM v i.inst_outputs ==> MEM v (fmp_prune_chain_vars fn root)` by
    metis_tac[fmp_prune_keep_output] >>
  `!v x. MEM v i.inst_outputs ==>
    fmp_prune_step_rel fn (set (fmp_prune_chain_vars fn root))
      (update_var v x s) t` by
    metis_tac[fmp_prune_update_ignored, MEM] >>
  Cases_on `i = param`
  >- (gvs[] >>
      qpat_x_assum `inst_wf i` mp_tac >>
      simp[inst_wf_def] >> strip_tac >>
      rename1 `i.inst_operands = [Lit idx]` >>
      `w2n idx < LENGTH s.vs_params` by metis_tac[] >>
      simp[step_inst_non_invoke, step_inst_base_def, is_terminator_def,
           update_var_def] >>
      fs[update_var_def]) >>
  `MEM i removed` by fs[fmp_prune_keep_def] >>
  `i.inst_opcode = ASSIGN` by
    (qpat_x_assum `EVERY _ removed` (mp_tac o SIMP_RULE std_ss [EVERY_MEM]) >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `?v out. i.inst_operands = [Var v] /\ i.inst_outputs = [out]` by
    (qpat_x_assum `fmp_prune_dead_chain fn root = SOME removed` mp_tac >>
     simp[fmpPruneDefsTheory.fmp_prune_dead_chain_def, AllCaseEqs()] >> strip_tac >>
     qpat_x_assum `fmp_prune_chain_insts _ _ = removed` (SUBST_ALL_TAC o SYM) >>
     fs[fmp_prune_chain_insts_mem, inst_wf_def, LENGTH_EQ_NUM_compute] >>
     metis_tac[MEM]) >>
  `?x. lookup_var v s = SOME x` by
    (Cases_on `lookup_var v s` >> gvs[]) >>
  simp[step_inst_non_invoke, step_inst_base_def, is_terminator_def,
       eval_operand_def, update_var_def] >>
  fs[update_var_def]
QED

Theorem fmp_prune_skip_step:
  fn_shape_ok fn /\ fmp_prune_dead_chain fn root = SOME removed /\
  param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
  MEM i (fn_insts fn) /\ inst_wf i /\
  ~fmp_prune_keep first param removed i /\ i.inst_opcode <> PHI /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v s <> NONE) /\
  (!idx. i.inst_opcode = FMP_PARAM /\ i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params) /\
  fmp_prune_step_rel fn (set (fmp_prune_chain_vars fn root)) s t ==>
  ~is_terminator i.inst_opcode /\
  ?s'. step_inst fuel ctx i s = OK s' /\
       s'.vs_params = s.vs_params /\
       fmp_prune_step_rel fn (set (fmp_prune_chain_vars fn root)) s' t
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o2UnitShapeDefsTheory.fn_shape_ok_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_skip_step_at))
QED

Triviality fmp_prune_step_fields:
  fmp_prune_step_rel fn ignored s t ==>
  s.vs_labels = t.vs_labels /\ s.vs_fmp = t.vs_fmp /\
  s.vs_halted = t.vs_halted /\ s.vs_alloca_next = t.vs_alloca_next /\
  s.vs_allocas = t.vs_allocas /\ s.vs_initial_fmp = t.vs_initial_fmp /\
  s.vs_gas_readings = t.vs_gas_readings /\ s.vs_call_entry_fmp = t.vs_call_entry_fmp
Proof
  simp[fmp_prune_step_rel_def, execution_frame_def, fmp_prune_normalize_def,
       venom_state_component_equality]
QED

Triviality fmp_prune_operand_defined:
  fmp_prune_step_rel fn ignored s t /\
  (!v. op = Var v ==> v NOTIN ignored) ==>
  (eval_operand op s = NONE <=> eval_operand op t = NONE)
Proof
  strip_tac >> irule ld_supported_operand_defined >>
  reverse conj_tac >- metis_tac[fmp_prune_step_fields] >>
  qexists_tac `COMPL ignored` >> simp[] >>
  fs[fmp_prune_step_rel_def] >> metis_tac[]
QED

Triviality fmp_prune_update_pair:
  fmp_prune_step_rel fn ignored s t /\ (~retpc_var fn out ==> x = y) ==>
  fmp_prune_step_rel fn ignored (update_var out x s) (update_var out y t)
Proof
  simp[fmp_prune_step_rel_def, fmp_prune_normalize_def, update_var_def,
       lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> Cases_on `v = out` >> gvs[] >> metis_tac[]
QED

Triviality fmp_prune_assign_eval:
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [op] /\ i.inst_outputs = [out] /\
  (!v. op = Var v ==> v NOTIN ignored) /\
  fmp_prune_step_rel fn ignored s t /\ ~retpc_var fn out ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >> irule fmp_prune_eval_operand >>
  goal_assum (drule_at Any) >> rpt strip_tac >> gvs[] >>
  fs[retpc_var_def] >> metis_tac[ld_copy_nonopaque_input, MEM]
QED

Triviality fmp_prune_return_eval:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\
  MEM i.inst_opcode [RET; RETFMP; DRET] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  fmp_prune_step_rel fn ignored s t ==>
  (eval_operands i.inst_operands s = NONE /\ eval_operands i.inst_operands t = NONE) \/
  (eval_operands i.inst_operands s = SOME [] /\ eval_operands i.inst_operands t = SOME []) \/
  (?xs ys. eval_operands i.inst_operands s = SOME xs /\
           eval_operands i.inst_operands t = SOME ys /\
           xs <> [] /\ ys <> [] /\ FRONT xs = FRONT ys)
Proof
  strip_tac >>
  Cases_on `i.inst_operands` using SNOC_CASES
  >- simp[eval_operands_def] >>
  rename1 `i.inst_operands = SNOC last front` >>
  `eval_operands front s = eval_operands front t` by
    (irule fmp_prune_eval_operands >> goal_assum (drule_at Any) >>
     rpt strip_tac
     >- (fs[SNOC_APPEND] >> metis_tac[]) >>
     `MEM (Var v) (FRONT i.inst_operands)` by simp[FRONT_SNOC] >>
     `opaque_use_ok fn` by fs[fn_shape_ok_at_components] >>
     drule_all ld_retpc_return_front >> simp[]) >>
  `(eval_operand last s = NONE <=> eval_operand last t = NONE)` by
    (irule fmp_prune_operand_defined >> goal_assum (drule_at Any) >>
     fs[SNOC_APPEND] >> metis_tac[]) >>
  simp[SNOC_APPEND, eval_operands_append, eval_operands_def] >>
  Cases_on `eval_operands front t` >> simp[] >>
  Cases_on `eval_operand last s` >> Cases_on `eval_operand last t` >>
  gvs[GSYM SNOC_APPEND, FRONT_SNOC]
QED

Theorem fmp_prune_kept_special_at:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  MEM i.inst_opcode [ASSIGN; PARAM; FMP_PARAM; RETPC_PARAM; RET; RETFMP] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\
         i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\ w2n idx < LENGTH t.vs_params /\
         EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst fuel ctx i s)
    (step_inst fuel ctx (fmp_prune_kept_inst first n i) t)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (qpat_x_assum `inst_wf i` mp_tac >>
      simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> strip_tac >>
      rename1 `i.inst_operands = [op]` >> rename1 `i.inst_outputs = [out]` >>
      `(eval_operand op s = NONE <=> eval_operand op t = NONE)` by
        (irule fmp_prune_operand_defined >> goal_assum (drule_at Any) >> fs[]) >>
      `~retpc_var fn out ==> eval_operand op s = eval_operand op t` by
        (strip_tac >> irule fmp_prune_assign_eval >>
         goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
         qexists_tac `ignored` >> fs[] >> metis_tac[]) >>
      Cases_on `eval_operand op s` >> Cases_on `eval_operand op t` >>
      gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, lift_result_def] >>
      irule fmp_prune_update_pair >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [PARAM; FMP_PARAM]`
  >- (qpat_x_assum `MEM _ [PARAM; FMP_PARAM]` mp_tac >>
      simp[MEM] >> strip_tac >>
      qpat_x_assum `inst_wf i` mp_tac >>
      simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> strip_tac >>
      rename1 `i.inst_operands = [Lit idx]` >>
      first_x_assum (qspec_then `idx` mp_tac) >> simp[] >> strip_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs, lift_result_def] >>
      irule fmp_prune_update_pair >> simp[]) >>
  Cases_on `i.inst_opcode = RETPC_PARAM`
  >- (qpat_x_assum `inst_wf i` mp_tac >>
      simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> strip_tac >>
      rename1 `i.inst_outputs = [out]` >>
      `retpc_var fn out` by (simp[retpc_var_def] >> irule copy_phi_var_seed >> metis_tac[MEM]) >>
      Cases_on `first` >>
      simp[fmp_prune_kept_inst_def, fmpLowerDefsTheory.set_param_index_def,
           step_inst_non_invoke, step_inst_base_opcode_eqs, lift_result_def] >>
      irule fmp_prune_update_pair >> simp[]) >>
  `MEM i.inst_opcode [RET; RETFMP]` by fs[] >>
  `MEM i.inst_opcode [RET; RETFMP; DRET]` by fs[] >>
  qpat_x_assum `MEM _ [RET; RETFMP]` mp_tac >>
  simp[MEM] >> strip_tac >>
  drule_all fmp_prune_return_eval >> strip_tac >>
  `s.vs_fmp = t.vs_fmp` by metis_tac[fmp_prune_step_fields] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, lift_result_def] >>
  Cases_on `xs` >> Cases_on `ys` >>
  gvs[FRONT_DEF, lift_result_def, fmp_prune_step_rel_def]
QED

Theorem fmp_prune_kept_special:
  fn_shape_ok fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  MEM i.inst_opcode [ASSIGN; PARAM; FMP_PARAM; RETPC_PARAM; RET; RETFMP] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\
         i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\ w2n idx < LENGTH t.vs_params /\
         EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst fuel ctx i s)
    (step_inst fuel ctx (fmp_prune_kept_inst first n i) t)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o2UnitShapeDefsTheory.fn_shape_ok_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_kept_special_at))
QED

Triviality fmp_prune_invoke_restore:
  fmp_prune_step_rel fn ignored s t ==>
  fmp_prune_step_rel fn ignored
    (adopt_return_fmp ret (merge_callee_state s callee_s))
    (adopt_return_fmp ret (merge_callee_state t callee_s)) /\
  (adopt_return_fmp ret (merge_callee_state s callee_s)).vs_params = s.vs_params /\
  (adopt_return_fmp ret (merge_callee_state t callee_s)).vs_params = t.vs_params
Proof
  Cases_on `ret.iret_adopt_fmp` >>
  simp[adopt_return_fmp_def, merge_callee_state_def, fmp_prune_step_rel_def,
       lookup_var_def, fmp_prune_normalize_def, execution_frame_def,
       venom_state_component_equality] >> metis_tac[]
QED

Triviality fmp_prune_invoke_bind_fold:
  !bindings s t. fmp_prune_step_rel fn ignored s t ==>
    fmp_prune_step_rel fn ignored
      (FOLDL (\u (out,w). update_var out w u) s bindings)
      (FOLDL (\u (out,w). update_var out w u) t bindings) /\
    (FOLDL (\u (out,w). update_var out w u) s bindings).vs_params = s.vs_params /\
    (FOLDL (\u (out,w). update_var out w u) t bindings).vs_params = t.vs_params
Proof
  Induct >> simp[] >> qx_gen_tac `binding` >> Cases_on `binding` >> simp[] >>
  rpt gen_tac >> strip_tac >> rename1 `update_var out w s` >>
  `fmp_prune_step_rel fn ignored (update_var out w s) (update_var out w t)` by
    (irule fmp_prune_update_pair >> simp[]) >>
  first_x_assum drule >> simp[update_var_def]
QED

Triviality fmp_prune_observable_var:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  MEM (Var v) i.inst_operands ==> ~retpc_var fn v
Proof
  strip_tac >> irule ld_retpc_observable_operand >>
  conj_tac >- fs[fn_shape_ok_at_components] >>
  qexists_tac `i` >> fs[]
QED

Triviality fmp_prune_observed_operand:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  fmp_prune_step_rel fn ignored s t /\ MEM op i.inst_operands ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >> irule fmp_prune_eval_operand >>
  goal_assum (drule_at Any) >> rpt gen_tac >> disch_tac >> gvs[] >>
  metis_tac[SIMP_RULE (srw_ss()) [] fmp_prune_observable_var]
QED

Triviality fmp_prune_observed_operands:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  fmp_prune_step_rel fn ignored s t /\
  (!op. MEM op ops ==> MEM op i.inst_operands) ==>
  eval_operands ops s = eval_operands ops t
Proof
  strip_tac >> irule venomStateTheory.eval_operands_agree >>
  rpt strip_tac >> metis_tac[fmp_prune_observed_operand]
QED

Theorem fmp_prune_kept_invoke_at:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\ i.inst_opcode = INVOKE /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\
         i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\ w2n idx < LENGTH t.vs_params /\
         EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst fuel ctx i s)
    (step_inst fuel ctx (fmp_prune_kept_inst first n i) t)
Proof
  strip_tac >> simp[fmp_prune_kept_inst_def] >>
  pure_once_rewrite_tac[step_inst_def] >> simp[] >>
  Cases_on `decode_invoke i` >> simp[lift_result_def] >>
  rename1 `decode_invoke i = SOME call` >> Cases_on `call` >> simp[] >>
  rename1 `decode_invoke i = SOME (name,ops)` >>
  Cases_on `lookup_function name ctx.ctx_functions` >> simp[lift_result_def] >>
  `i.inst_operands = Label name :: ops` by
    fs[decode_invoke_def, AllCaseEqs()] >>
  `eval_operands ops s = eval_operands ops t` by
    (irule fmp_prune_observed_operands >> qexistsl_tac [`fn`, `i`, `ignored`] >>
     fs[] >> metis_tac[]) >>
  Cases_on `eval_operands ops t` >> simp[lift_result_def] >>
  rename1 `lookup_function name ctx.ctx_functions = SOME callee` >>
  rename1 `eval_operands ops t = SOME args` >>
  `setup_callee callee args s = setup_callee callee args t` by
    metis_tac[fmp_prune_setup_callee, fmp_prune_step_rel_def] >>
  Cases_on `setup_callee callee args t` >> simp[lift_result_def] >>
  rename1 `setup_callee callee args t = SOME entered` >>
  Cases_on `run_blocks fuel ctx callee entered` >> simp[lift_result_def] >>
  rename1 `run_blocks fuel ctx callee entered = IntRet ret returned` >>
  drule_then (qspecl_then [`ret`,`returned`] strip_assume_tac)
    fmp_prune_invoke_restore >>
  simp[bind_outputs_def] >> IF_CASES_TAC >> simp[lift_result_def] >>
  drule_then strip_assume_tac fmp_prune_invoke_bind_fold >>
  simp[]
QED

Theorem fmp_prune_kept_invoke:
  fn_shape_ok fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\ i.inst_opcode = INVOKE /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\
         i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\ w2n idx < LENGTH t.vs_params /\
         EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst fuel ctx i s)
    (step_inst fuel ctx (fmp_prune_kept_inst first n i) t)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o2UnitShapeDefsTheory.fn_shape_ok_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_kept_invoke_at))
QED

(* A projection can remove non-PHIs too, but may not expose a late PHI. *)
Triviality fmp_prune_phi_prefix_cons:
  (!i j. i < j /\ j < LENGTH (h::xs) /\ (EL j (h::xs)).inst_opcode = PHI ==>
         (EL i (h::xs)).inst_opcode = PHI) ==>
  (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
         (EL i xs).inst_opcode = PHI) /\
  (h.inst_opcode <> PHI ==> EVERY (\i. i.inst_opcode <> PHI) (h::xs))
Proof
  simp[GSYM (BETA_RULE
    (Q.ISPEC `\inst. inst.inst_opcode = PHI`
      (Q.GEN `P` fmpStepListTheory.list_prefix_indexed))),
    fmpStepListTheory.list_prefix_def]
QED

Theorem fmp_prune_phi_prefix_index:
  !xs keep edit.
    (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
           (EL i xs).inst_opcode = PHI) /\
    (!i. MEM i xs ==> (edit i).inst_opcode = i.inst_opcode) ==>
    phi_prefix_length (MAP edit (FILTER keep xs)) =
      LENGTH (FILTER keep (TAKE (phi_prefix_length xs) xs))
Proof
  Induct >- simp[phi_prefix_length_def] >> rpt gen_tac >> strip_tac >>
  drule fmp_prune_phi_prefix_cons >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`(edit h).inst_opcode = PHI` by metis_tac[MEM] >>
      Cases_on `keep h` >> simp[phi_prefix_length_def] >>
      first_x_assum irule >> metis_tac[MEM]) >>
  simp[SimpRHS, phi_prefix_length_def] >> irule no_phis_phi_prefix_length_zero >>
  fs[EVERY_MEM, MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Triviality fmp_prune_eval_one_phi_pair:
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN D) /\
  fmp_prune_step_rel fn D s t /\ eval_one_phi s i = SOME (out,x) ==>
  ?y. eval_one_phi t i = SOME (out,y) /\ (~retpc_var fn out ==> x = y)
Proof
  strip_tac >>
  `s.vs_prev_bb = t.vs_prev_bb` by fs[fmp_prune_step_rel_def] >>
  gvs[eval_one_phi_def, AllCaseEqs()] >>
  rename1 `eval_operand op s = SOME x` >>
  `!v. op = Var v ==> v NOTIN D` by metis_tac[resolve_phi_MEM_el] >>
  `(eval_operand op s = NONE <=> eval_operand op t = NONE)` by
    (irule fmp_prune_operand_defined >> metis_tac[]) >>
  Cases_on `eval_operand op t` >> gvs[] >>
  strip_tac >>
  `eval_operand op s = eval_operand op t` suffices_by simp[] >>
  irule fmp_prune_eval_operand >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >>
  fs[retpc_var_def] >> metis_tac[ld_phi_nonopaque_selected_input, MEM]
QED

(* Parallel reads use the original states s and t at every recursive call.
   The head output is written only after processing all tail PHIs. *)
Theorem fmp_prune_eval_phis_pair:
  !xs keep edit fn D s t u.
    (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
           (EL i xs).inst_opcode = PHI) /\
    (!i. MEM i xs ==> (edit i).inst_opcode = i.inst_opcode) /\
    (!i. MEM i xs /\ i.inst_opcode = PHI ==>
       MEM i (fn_insts fn) /\ edit i = i /\
       (keep i ==> !v. MEM (Var v) i.inst_operands ==> v NOTIN D) /\
       (~keep i ==> !v. MEM v i.inst_outputs ==> v IN D)) /\
    fmp_prune_step_rel fn D s t /\ eval_phis s xs = OK u ==>
    ?v. eval_phis t (MAP edit (FILTER keep xs)) = OK v /\
        fmp_prune_step_rel fn D u v /\ u.vs_params = s.vs_params /\
        v.vs_params = t.vs_params
Proof
  Induct >- simp[eval_phis_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`?out x us. eval_one_phi s h = SOME (out,x) /\
                   eval_phis s xs = OK us /\ u = update_var out x us` by
        (qpat_x_assum `eval_phis s (h::xs) = OK u` mp_tac >>
         simp[eval_phis_def, AllCaseEqs(), PULL_EXISTS] >> metis_tac[]) >>
      `?vt. eval_phis t (MAP edit (FILTER keep xs)) = OK vt /\
            fmp_prune_step_rel fn D us vt /\ us.vs_params = s.vs_params /\
            vt.vs_params = t.vs_params` by
        (first_x_assum irule >> drule fmp_prune_phi_prefix_cons >>
         simp[] >> metis_tac[MEM]) >>
      Cases_on `keep h`
      >- (`edit h = h /\ MEM h (fn_insts fn) /\
           (!v. MEM (Var v) h.inst_operands ==> v NOTIN D)` by metis_tac[MEM] >>
          drule_all fmp_prune_eval_one_phi_pair >> strip_tac >>
          qexists_tac `update_var out y vt` >> simp[eval_phis_def] >>
          irule fmp_prune_update_pair >> simp[]) >>
      `MEM out h.inst_outputs` by fs[eval_one_phi_def, AllCaseEqs(), MEM] >>
      qexists_tac `vt` >> simp[] >>
      irule fmp_prune_update_ignored >> metis_tac[MEM]) >>
  `phi_prefix_length (MAP edit (FILTER keep (h::xs))) = 0` by
    (drule_all fmp_prune_phi_prefix_index >> simp[phi_prefix_length_def]) >>
  fs[eval_phis_def, analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok]
QED

(* The step relation is independent of either instruction index. *)
Theorem fmp_prune_step_rel_set_index:
  (fmp_prune_step_rel fn D (s with vs_inst_idx := j) t <=>
   fmp_prune_step_rel fn D s t) /\
  (fmp_prune_step_rel fn D s (t with vs_inst_idx := k) <=>
   fmp_prune_step_rel fn D s t)
Proof
  simp[fmp_prune_step_rel_def, fmp_prune_normalize_def, execution_frame_def,
       lookup_var_def]
QED

Triviality fmp_prune_step_rel_halted:
  fmp_prune_step_rel fn D s t ==> s.vs_halted = t.vs_halted
Proof
  metis_tac[fmp_prune_step_fields]
QED

(* With a known instruction on each side, only OK/OK needs a continuation.
   All other results are passed through unchanged by exec_block. *)
Triviality fmp_prune_exec_kept_lift:
  !i i' R.
  get_instruction b s.vs_inst_idx = SOME i /\
  get_instruction b' t.vs_inst_idx = SOME i' /\
  i'.inst_opcode = i.inst_opcode /\
  lift_result R Tm Ab (step_inst fuel ctx i s) (step_inst fuel ctx i' t) /\
  (!u v. step_inst fuel ctx i s = OK u /\ step_inst fuel ctx i' t = OK v /\
         R u v ==>
         (u.vs_halted = v.vs_halted) /\
         (is_terminator i.inst_opcode ==>
          (if u.vs_halted then Tm u v else R' u v)) /\
         (~is_terminator i.inst_opcode ==>
          lift_result R' Tm Ab
            (exec_block fuel ctx b (u with vs_inst_idx := SUC s.vs_inst_idx))
            (exec_block fuel ctx b' (v with vs_inst_idx := SUC t.vs_inst_idx)))) ==>
  lift_result R' Tm Ab (exec_block fuel ctx b s) (exec_block fuel ctx b' t)
Proof
  rpt gen_tac >> strip_tac >> pure_once_rewrite_tac[exec_block_def] >> simp[] >>
  Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx i' t` >>
  gvs[lift_result_def] >> Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
  rename1 `if h.vs_halted then Halt _ else OK _` >>
  Cases_on `h.vs_halted` >> gvs[lift_result_def]
QED

Triviality fmp_prune_suffix_next:
  bb_well_formed b /\ b.bb_label = s.vs_current_bb /\
  j < LENGTH b.bb_instructions /\ i = EL j b.bb_instructions /\ inst_wf i /\
  i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\
  sue_boundary_defined fn b j s /\ fn_reachable fn s.vs_current_bb /\
  step_inst fuel ctx i s = OK u ==>
  SUC j < LENGTH b.bb_instructions /\
  b.bb_label = u.vs_current_bb /\ fn_reachable fn u.vs_current_bb /\
  sue_boundary_defined fn b (SUC j) (u with vs_inst_idx := SUC j)
Proof
  strip_tac >> conj_tac
  >- metis_tac[venomExecPropsTheory.non_terminator_not_last] >>
  drule_all venomInstPropsTheory.step_preserves_control_flow >> strip_tac >>
  simp[] >> irule sue_boundary_defined_step >> metis_tac[]
QED

Triviality fmp_prune_suffix_instruction:
  wf_function fn /\ fn_inst_wf fn /\ MEM b fn.fn_blocks /\
  phi_prefix_length b.bb_instructions <= j /\ j < LENGTH b.bb_instructions /\
  i = EL j b.bb_instructions ==>
  bb_well_formed b /\ EVERY inst_wf b.bb_instructions /\
  MEM i b.bb_instructions /\ inst_wf i /\
  i.inst_opcode <> PHI /\ get_instruction b j = SOME i
Proof
  strip_tac >>
  `bb_well_formed b /\ EVERY inst_wf b.bb_instructions` by
    metis_tac[wf_function_def, fn_inst_wf_def, EVERY_MEM] >>
  `i.inst_opcode <> PHI` by metis_tac[sue_phi_suffix_nonphi] >>
  simp[get_instruction_def, EL_MEM] >> metis_tac[EVERY_MEM, EL_MEM]
QED

(* Read the assumed step contract at a concrete source cursor. *)
Theorem fmp_prune_block_step_at:
  fmp_prune_block_steps fn fn' D keep edit /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\
  j < LENGTH b.bb_instructions /\ i = EL j b.bb_instructions /\
  i.inst_opcode <> PHI /\ b.bb_label = s.vs_current_bb /\
  sue_boundary_defined fn b j s /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  !fuel ctx. if keep q i then
    lift_result
      (\u v. fmp_prune_step_rel fn D u v /\
             u.vs_params = s.vs_params /\ v.vs_params = t.vs_params)
      (\u v. execution_frame (fmp_prune_normalize u) =
             execution_frame (fmp_prune_normalize v))
      (\u v. execution_frame (fmp_prune_normalize u) =
             execution_frame (fmp_prune_normalize v))
      (step_inst fuel ctx i s) (step_inst fuel ctx (edit q i) t)
  else
    ~is_terminator i.inst_opcode /\
    ?u. step_inst fuel ctx i s = OK u /\ u.vs_params = s.vs_params /\
        fmp_prune_step_rel fn D u t
Proof
  strip_tac >> qpat_x_assum `fmp_prune_block_steps _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[fmp_prune_block_steps_def, LET_THM] >> metis_tac[]
QED

Theorem fmp_prune_exec_suffix:
  fmp_prune_layout fn fn' D keep edit /\
  fmp_prune_block_steps fn fn' D keep edit /\ wf_function fn /\ fn_inst_wf fn /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  b.bb_label = s.vs_current_bb /\ fn_reachable fn s.vs_current_bb /\
  phi_prefix_length b.bb_instructions <= j /\ j < LENGTH b.bb_instructions /\
  sue_boundary_defined fn b j s /\ s.vs_inst_idx = j /\
  t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE j b.bb_instructions)) /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  lift_result
    (\u v. fmp_prune_raw_ready fn u /\
           fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v)
    (\u v. execution_frame (fmp_prune_normalize u) =
           execution_frame (fmp_prune_normalize v))
    (\u v. execution_frame (fmp_prune_normalize u) =
           execution_frame (fmp_prune_normalize v))
    (exec_block fuel ctx b s) (exec_block fuel ctx b' t)
Proof
  qid_spec_tac `t` >> qid_spec_tac `s` >>
  completeInduct_on `LENGTH b.bb_instructions - j` >> rpt strip_tac >>
  qabbrev_tac `rank = \k. LENGTH (FILTER (keep q) (TAKE k b.bb_instructions))` >>
  qabbrev_tac `i = EL j b.bb_instructions` >>
  `MEM b fn.fn_blocks` by fs[EL_MEM] >>
  `i = EL j b.bb_instructions` by simp[Abbr `i`] >>
  drule_all_then strip_assume_tac fmp_prune_suffix_instruction >>
  `t.vs_inst_idx = rank j` by gvs[Abbr `rank`] >>
  `get_instruction b s.vs_inst_idx = SOME i` by gvs[] >>
  `!u v. step_inst fuel ctx i s = OK u /\ ~is_terminator i.inst_opcode /\
         v.vs_inst_idx = rank (SUC j) /\
         fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v ==>
         lift_result
           (\a z. fmp_prune_raw_ready fn a /\ fmp_prune_params_rel fn fn' a z /\
                  fmp_prune_step_rel fn D a z)
           (\a z. execution_frame (fmp_prune_normalize a) =
                  execution_frame (fmp_prune_normalize z))
           (\a z. execution_frame (fmp_prune_normalize a) =
                  execution_frame (fmp_prune_normalize z))
           (exec_block fuel ctx b (u with vs_inst_idx := SUC j))
           (exec_block fuel ctx b' v)` by
    (qx_gen_tac `u` >> qx_gen_tac `target` >> strip_tac >>
     drule_all fmp_prune_suffix_next >> strip_tac >>
     qpat_x_assum `!m. _` (qspec_then `LENGTH b.bb_instructions - SUC j` mp_tac) >>
     (impl_tac >- decide_tac) >> disch_then (qspecl_then [`b`, `SUC j`] mp_tac) >>
     simp[] >> disch_then irule >>
     qpat_x_assum `b = EL q _` (pure_once_rewrite_tac o single o SYM) >>
     fs[fmp_prune_step_rel_set_index, fmp_prune_params_rel_def] >> decide_tac) >>
  `if keep q i then
     rank j < LENGTH b'.bb_instructions /\
     EL (rank j) b'.bb_instructions = edit q i /\ rank (SUC j) = SUC (rank j)
   else rank (SUC j) = rank j` by
    (drule_all fmp_prune_project_index >>
     simp[Abbr `rank`, Abbr `i`]) >>
  qpat_x_assum `!m. m < _ ==> _` kall_tac >>
  `(edit q i).inst_opcode = i.inst_opcode` by
    (drule_all_then (drule_then strip_assume_tac o cj 4) fmp_prune_layout_at >>
     first_assum ACCEPT_TAC) >>
  drule_all_then (qspecl_then [`fuel`, `ctx`] mp_tac) fmp_prune_block_step_at >>
  qpat_x_assum `b = EL q fn.fn_blocks` (pure_once_rewrite_tac o single o SYM) >>
  qpat_x_assum `i = EL j b.bb_instructions` (pure_once_rewrite_tac o single o SYM) >>
  `EL j b.bb_instructions = i` by simp[Abbr `i`] >>
  qpat_x_assum `b' = EL q fn'.fn_blocks` kall_tac >>
  Cases_on `keep q i` >> FULL_SIMP_TAC bool_ss [] >> strip_tac
  >- suspend "kept" >>
  drule_all_then SUBST1_TAC blockSimHelpersTheory.exec_block_step >>
  qpat_assum `s.vs_inst_idx = j` (pure_once_rewrite_tac o single) >>
  first_x_assum irule >> simp[] >> fs[fmp_prune_params_rel_def]
QED

Resume fmp_prune_exec_suffix[kept]:
  `get_instruction b' t.vs_inst_idx = SOME (edit q i)` by simp[get_instruction_def] >>
  ho_match_mp_tac (Q.SPECL [`i`, `(edit : num -> instruction -> instruction) q i`,
    `\u v. fmp_prune_step_rel fn D u v /\
           u.vs_params = s.vs_params /\ v.vs_params = t.vs_params`]
    fmp_prune_exec_kept_lift) >>
  FULL_SIMP_TAC bool_ss [] >> qx_gen_tac `u` >> qx_gen_tac `target` >> strip_tac >>
  conj_tac >- metis_tac[fmp_prune_step_rel_halted] >>
  conj_tac
  >- (strip_tac >> Cases_on `u.vs_halted` >> simp[]
      >- fs[fmp_prune_step_rel_def] >>
      conj_tac >- (irule fmp_prune_raw_ready_exit >> metis_tac[]) >>
      fs[fmp_prune_params_rel_def]) >>
  strip_tac >>
  qpat_assum `s.vs_inst_idx = j` (pure_once_rewrite_tac o single) >>
  qpat_assum `t.vs_inst_idx = rank j` (pure_once_rewrite_tac o single) >>
  first_x_assum irule >>
  simp[fmp_prune_step_rel_set_index] >> fs[fmp_prune_params_rel_def]
QED

Finalise fmp_prune_exec_suffix

Triviality fmp_prune_frame_cursor:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s0 /\
  frame_reach ctx fn s0 i s /\ MEM b fn.fn_blocks /\
  b.bb_label = s.vs_current_bb /\ j < LENGTH b.bb_instructions /\
  i = EL j b.bb_instructions /\ s.vs_inst_idx = j ==>
  fn_reachable fn s.vs_current_bb /\ sue_boundary_defined fn b j s /\
  i.inst_opcode <> PHI
Proof
  strip_tac >>
  drule_then strip_assume_tac o1ContractSueTheory.sue_frame_reach_defined >>
  `fn_reachable fn s.vs_current_bb /\ sue_boundary_defined fn b j s /\
   phi_prefix_length b.bb_instructions <= j` by
    metis_tac[o1ContractSueTheory.sue_frame_defined_def] >>
  metis_tac[sue_phi_suffix_nonphi, wf_function_bb_well_formed]
QED

Triviality fmp_prune_frame_next:
  wf_function fn /\ frame_reach ctx fn s0 i s /\ MEM b fn.fn_blocks /\
  b.bb_label = s.vs_current_bb /\ j < LENGTH b.bb_instructions /\
  i = EL j b.bb_instructions /\ s.vs_inst_idx = j /\
  ~is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u ==>
  SUC j < LENGTH b.bb_instructions /\ b.bb_label = u.vs_current_bb /\
  frame_reach ctx fn s0 (EL (SUC j) b.bb_instructions) (u with vs_inst_idx := SUC j)
Proof
  strip_tac >>
  `SUC j < LENGTH b.bb_instructions` by
    metis_tac[wf_function_bb_well_formed, venomExecPropsTheory.non_terminator_not_last] >>
  drule_all venomInstPropsTheory.step_preserves_control_flow >> strip_tac >> simp[] >>
  qpat_assum `s.vs_inst_idx = j` (SUBST1_TAC o SYM) >>
  irule (cj 2 frame_reach_rules) >> conj_tac
  >- (simp[active_inst_def] >> qexists_tac `b` >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`fuel`, `i`] >> metis_tac[]
QED

(* A skipped position is a successful source step only.  The successor
   stays active in the same source block, with the target state fixed. *)
Triviality fmp_prune_reach_skip:
  fmp_prune_block_steps fn fn' D keep edit /\
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s0 /\
  frame_reach ctx fn s0 i s /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\
  b.bb_label = s.vs_current_bb /\ j < LENGTH b.bb_instructions /\
  i = EL j b.bb_instructions /\ s.vs_inst_idx = j /\ ~keep q i /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  ?u. SUC j < LENGTH b.bb_instructions /\ u.vs_inst_idx = SUC j /\
      b.bb_label = u.vs_current_bb /\
      frame_reach ctx fn s0 (EL (SUC j) b.bb_instructions) u /\
      fmp_prune_params_rel fn fn' u t /\ fmp_prune_step_rel fn D u t
Proof
  strip_tac >> `MEM b fn.fn_blocks` by metis_tac[EL_MEM] >>
  drule_all_then strip_assume_tac fmp_prune_frame_cursor >>
  drule_all_then (qspecl_then [`0`, `ctx`] mp_tac) fmp_prune_block_step_at >>
  qpat_assum `b = EL q fn.fn_blocks` (pure_once_rewrite_tac o single o SYM) >>
  qpat_assum `i = EL j b.bb_instructions` (pure_once_rewrite_tac o single o SYM) >>
  FULL_SIMP_TAC bool_ss [] >> strip_tac >>
  `SUC j < LENGTH b.bb_instructions /\ b.bb_label = u.vs_current_bb /\
   frame_reach ctx fn s0 (EL (SUC j) b.bb_instructions)
     (u with vs_inst_idx := SUC j)` by metis_tac[fmp_prune_frame_next] >>
  qexists_tac `u with vs_inst_idx := SUC j` >>
  qpat_x_assum `b = EL q fn.fn_blocks` SUBST_ALL_TAC >>
  fs[fmp_prune_step_rel_set_index, fmp_prune_params_rel_def] >> metis_tac[]
QED

(* A target position in the filtered block is reached by consuming only
   omitted source instructions until the next kept one. *)
Theorem fmp_prune_reach_next_kept:
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s0 /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  frame_reach ctx fn s0 (EL j b.bb_instructions) s /\
  b.bb_label = s.vs_current_bb /\ s.vs_inst_idx = j /\ j < LENGTH b.bb_instructions /\
  t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE j b.bb_instructions)) /\
  t.vs_inst_idx < LENGTH b'.bb_instructions /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  ?k u i. j <= k /\ k < LENGTH b.bb_instructions /\ u.vs_inst_idx = k /\
          i = EL k b.bb_instructions /\ keep q i /\ frame_reach ctx fn s0 i u /\
          t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE k b.bb_instructions)) /\
          EL t.vs_inst_idx b'.bb_instructions = edit q i /\
          (edit q i).inst_id = i.inst_id /\ (edit q i).inst_opcode = i.inst_opcode /\
          fmp_prune_params_rel fn fn' u t /\ fmp_prune_step_rel fn D u t
Proof
  qid_spec_tac `s` >> completeInduct_on `LENGTH b.bb_instructions - j` >>
  rpt strip_tac >>
  qabbrev_tac `rank = \k. LENGTH (FILTER (keep q) (TAKE k b.bb_instructions))` >>
  qabbrev_tac `i = EL j b.bb_instructions` >>
  `i = EL j b.bb_instructions` by simp[Abbr `i`] >>
  `if keep q i then
     rank j < LENGTH b'.bb_instructions /\
     EL (rank j) b'.bb_instructions = edit q i /\ rank (SUC j) = SUC (rank j)
   else rank (SUC j) = rank j` by
    (drule_all fmp_prune_project_index >>
     simp[Abbr `rank`, Abbr `i`]) >>
  Cases_on `keep q i` >>
  first_assum (fn h => qpat_x_assum `if keep q i then _ else _`
                         (strip_assume_tac o REWRITE_RULE [h]))
  >- (qpat_x_assum `!m. m < _ ==> _` kall_tac >>
      `MEM i b.bb_instructions` by metis_tac[EL_MEM] >>
      `(edit q i).inst_id = i.inst_id /\ (edit q i).inst_opcode = i.inst_opcode` by
        (drule_all_then (drule_then strip_assume_tac o cj 4) fmp_prune_layout_at >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      `t.vs_inst_idx = rank j` by simp[Abbr `rank`] >>
      `EL t.vs_inst_idx b'.bb_instructions = edit q i` by
        (qpat_assum `t.vs_inst_idx = rank j` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
      map_every qexists_tac [`j`, `s`, `i`] >>
      simp_tac std_ss [arithmeticTheory.LESS_EQ_REFL] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all fmp_prune_reach_skip >> strip_tac >>
  `t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE (SUC j) b.bb_instructions))` by
    (qpat_x_assum `rank (SUC j) = rank j` mp_tac >> simp[Abbr `rank`]) >>
  qpat_x_assum `!m. m < _ ==> _` (qspec_then `LENGTH b.bb_instructions - SUC j` mp_tac) >>
  (impl_tac >- decide_tac) >>
  disch_then (qspecl_then [`b`, `SUC j`] mp_tac) >> rewrite_tac[] >>
  disch_then (qspec_then `u` mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `k` (qx_choose_then `v'` (qx_choose_then `i'` strip_assume_tac))) >>
  map_every qexists_tac [`k`, `v'`, `i'`] >>
  conj_tac >- decide_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Align indices only for applying base equivalence: neither the paired
   invariant nor its terminal observations compare instruction indices. *)
Triviality fmp_prune_base_norm0:
  ~MEM i.inst_opcode [PARAM; FMP_PARAM; RETPC_PARAM; PHI; ASSIGN;
                      RET; RETFMP; DRET; INVOKE] ==>
  exec_result_map (\u. fmp_prune_normalize u with vs_inst_idx := 0)
    (step_inst_base i (fmp_prune_normalize s with vs_inst_idx := 0)) =
  exec_result_map (\u. fmp_prune_normalize u with vs_inst_idx := 0)
    (step_inst_base i s)
Proof
  strip_tac >> drule fmp_prune_base_restore >>
  disch_then (qspec_then `s` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (mp_tac (Q.SPECL [`i`, `fmp_prune_normalize s`, `0`]
                 terminator_step_inst_base_idx_norm0) >> simp[] >>
      Cases_on `step_inst_base i (fmp_prune_normalize s with vs_inst_idx := 0)` >>
      Cases_on `step_inst_base i (fmp_prune_normalize s)` >>
      gvs[exec_result_map_def, fmp_prune_normalize_def, venom_state_component_equality]) >>
  simp[step_inst_inst_idx_indep] >>
  Cases_on `step_inst_base i (fmp_prune_normalize s)` >>
  simp[exec_result_map_def, fmp_prune_normalize_def]
QED

Triviality fmp_prune_result_norm0:
  result_equiv D r q ==>
  result_equiv D
    (exec_result_map (\u. fmp_prune_normalize u with vs_inst_idx := 0) r)
    (exec_result_map (\u. fmp_prune_normalize u with vs_inst_idx := 0) q)
Proof
  Cases_on `r` >> Cases_on `q` >>
  simp[result_equiv_def, exec_result_map_def, state_equiv_def,
       execution_equiv_def, lookup_var_def, execution_frame_def,
       fmp_prune_normalize_def, venom_state_component_equality]
QED

Triviality fmp_prune_base_ok_params:
  ~MEM i.inst_opcode [PARAM; FMP_PARAM; RETPC_PARAM; PHI; ASSIGN;
                      RET; RETFMP; DRET; INVOKE] /\
  step_inst_base i s = OK u ==> u.vs_params = s.vs_params
Proof
  strip_tac >> drule fmp_prune_base_restore >>
  disch_then (qspec_then `s` mp_tac) >>
  Cases_on `step_inst_base i (fmp_prune_normalize s)` >> simp[exec_result_map_def]
QED

(* Domain, not value equality, is the invariant for copied return tokens. *)
Triviality fmp_prune_base_ok_lookup_none:
  step_inst_base i s = OK u /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE ==>
  (lookup_var v u = NONE <=>
   lookup_var v s = NONE /\ (is_terminator i.inst_opcode \/ ~MEM v i.inst_outputs))
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- (`step_inst 0 ctx i s = OK u` by simp[step_inst_non_invoke] >>
      drule_all venomExecProofsTheory.step_terminator_preserves_vars >> simp[]) >>
  drule_all venomExecProofsTheory.step_inst_base_fdom >>
  simp[lookup_var_def, finite_mapTheory.FLOOKUP_DEF]
QED

Triviality fmp_prune_norm0_fields:
  execution_frame (fmp_prune_normalize u with vs_inst_idx := 0) =
    execution_frame (fmp_prune_normalize u) /\
  (fmp_prune_normalize u).vs_current_bb = u.vs_current_bb /\
  (fmp_prune_normalize u).vs_prev_bb = u.vs_prev_bb /\
  lookup_var v (fmp_prune_normalize u with vs_inst_idx := 0) = lookup_var v u
Proof
  simp[execution_frame_def, fmp_prune_normalize_def, lookup_var_def]
QED

Triviality fmp_prune_kept_base:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  ~MEM i.inst_opcode [PARAM; FMP_PARAM; RETPC_PARAM; PHI; ASSIGN;
                      RET; RETFMP; DRET; INVOKE] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst_base i s) (step_inst_base i t)
Proof
  strip_tac >> qabbrev_tac `D = ignored UNION {v | retpc_var fn v}` >>
  `state_equiv D (fmp_prune_normalize s with vs_inst_idx := 0)
                 (fmp_prune_normalize t with vs_inst_idx := 0)` by
    (fs[state_equiv_def, execution_equiv_def, Abbr `D`, fmp_prune_step_rel_def,
        fmp_prune_norm0_fields] >> metis_tac[]) >>
  `!v. MEM (Var v) i.inst_operands ==> v NOTIN D` by
    (simp[Abbr `D`] >> rpt gen_tac >> disch_tac >>
     fs[] >> metis_tac[SIMP_RULE (srw_ss()) [] fmp_prune_observable_var]) >>
  drule_all step_inst_base_result_equiv >>
  disch_then (mp_tac o MATCH_MP fmp_prune_result_norm0) >>
  simp[fmp_prune_base_norm0] >>
  Cases_on `step_inst_base i s` >> Cases_on `step_inst_base i t` >>
  simp[result_equiv_def, lift_result_def, exec_result_map_def,
       state_equiv_def, execution_equiv_def, fmp_prune_norm0_fields] >>
  strip_tac >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[] >>
  conj_tac
  >- (simp[fmp_prune_step_rel_def] >> qx_gen_tac `x` >> strip_tac >>
      Cases_on `retpc_var fn x`
      >- (`lookup_var x s = NONE <=> lookup_var x t = NONE` by
            (qpat_assum `fmp_prune_step_rel _ _ _ _` mp_tac >>
             simp_tac std_ss [fmp_prune_step_rel_def] >> metis_tac[]) >>
          drule_all fmp_prune_base_ok_lookup_none >> rpt strip_tac >>
          metis_tac[fmp_prune_base_ok_lookup_none]) >>
      `x NOTIN D` by simp[Abbr `D`] >> metis_tac[]) >>
  conj_tac >> irule fmp_prune_base_ok_params >> qexists_tac `i` >> simp[]
QED

Theorem fmp_prune_kept_step_at:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\
         i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\ w2n idx < LENGTH t.vs_params /\
         EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst fuel ctx i s)
    (step_inst fuel ctx (fmp_prune_kept_inst first n i) t)
Proof
  strip_tac >>
  Cases_on `MEM i.inst_opcode [ASSIGN; PARAM; FMP_PARAM; RETPC_PARAM; RET; RETFMP]`
  >- (irule fmp_prune_kept_special_at >> simp[] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (irule fmp_prune_kept_invoke_at >> simp[] >> metis_tac[]) >>
  `i.inst_opcode <> RETPC_PARAM` by fs[] >>
  asm_simp_tac std_ss [fmp_prune_kept_inst_def, step_inst_non_invoke] >>
  irule fmp_prune_kept_base >> fs[] >> metis_tac[]
QED

Theorem fmp_prune_kept_step:
  fn_shape_ok fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\
         i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\ w2n idx < LENGTH t.vs_params /\
         EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params) /\
  fmp_prune_step_rel fn ignored s t ==>
  lift_result
    (\s' t'. fmp_prune_step_rel fn ignored s' t' /\
             s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params)
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (\s' t'. execution_frame (fmp_prune_normalize s') =
             execution_frame (fmp_prune_normalize t'))
    (step_inst fuel ctx i s)
    (step_inst fuel ctx (fmp_prune_kept_inst first n i) t)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o2UnitShapeDefsTheory.fn_shape_ok_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_kept_step_at))
QED

(* Read both slot bounds at one source cursor. For an omitted FMP_PARAM
   only the source bound is needed. *)
Theorem fmp_prune_layout_steps_at:
  o1_fn_shape_at shape ctx0 fn /\ wf_ssa fn /\ fmp_prune_layout fn fn' D keep edit /\
  ((fn' = fn /\ D = {} /\ keep = (\q i. T) /\ edit = (\q. I)) \/
   ?param root removed.
     fn_hidden_fmp_param fn = SOME param /\
     param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
     fmp_prune_dead_chain fn root = SOME removed /\
     D = set (fmp_prune_chain_vars fn root) /\
     keep = (\q. fmp_prune_keep (q = 0) param removed) /\
     edit = (\q. fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))) /\
     (!q. q < LENGTH fn.fn_blocks ==>
       EL q fn'.fn_blocks =
         fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn))
           param removed (EL q fn.fn_blocks))) /\
  (!q i idx s t.
     q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
     MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] /\
     fmp_prune_params_rel fn fn' s t ==>
     w2n idx < LENGTH s.vs_params /\
     (keep q i ==> w2n idx < LENGTH t.vs_params /\
                   EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params)) ==>
  fmp_prune_block_steps fn fn' D keep edit
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp_tac bool_ss [fmp_prune_block_steps_def, LET_THM] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `b = EL q fn.fn_blocks` >> qabbrev_tac `i = EL j b.bb_instructions` >>
  `MEM b fn.fn_blocks /\ MEM i b.bb_instructions` by
    simp[Abbr `b`, Abbr `i`, EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn /\ no_dret fn` by
    metis_tac[fmp_prune_shape_fields] >>
  `inst_wf i /\ i.inst_opcode <> DRET` by
    metis_tac[fn_inst_wf_def, dretDesugarDefsTheory.no_dret_def] >>
  `!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] ==>
         w2n idx < LENGTH s.vs_params /\
         (keep q i ==> w2n idx < LENGTH t.vs_params /\
                       EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params)` by
    (rpt strip_tac >>
     qpat_assum `!q i idx s t. _`
       (qspecl_then [`q`, `i`, `idx`, `s`, `t`] mp_tac) >>
     qpat_assum `Abbrev (b = _)`
       (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[]) >>
  `keep q i ==> !v. MEM (Var v) i.inst_operands ==> v NOTIN D` by
    (`b = EL q fn.fn_blocks` by simp[Abbr `b`] >>
     drule_all_then (drule_then strip_assume_tac o cj 4) fmp_prune_layout_at >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `_ \/ (?param root removed. _)` strip_assume_tac
  >- (FULL_SIMP_TAC bool_ss [combinTheory.I_THM, NOT_IN_EMPTY] >>
      irule (SIMP_RULE bool_ss [fmp_prune_kept_inst_def]
        (Q.INST [`first` |-> `F`] fmp_prune_kept_step_at)) >> simp[] >> metis_tac[]) >>
  Cases_on `keep q i` >> FULL_SIMP_TAC bool_ss []
  >- (irule fmp_prune_kept_step_at >> simp[] >> metis_tac[]) >>
  irule fmp_prune_skip_step_at >> simp[] >> conj_tac
  >- (rpt gen_tac >> disch_tac >> simp[lookup_var_def, finite_mapTheory.FLOOKUP_DEF] >>
      irule sue_boundary_operand_defined >> qexistsl_tac [`b`, `fn`, `j`] >>
      fs[Abbr `i`]) >>
  conj_tac
  >- (qexistsl_tac [`q = 0`, `param`] >> simp[] >>
      qpat_x_assum `~keep q i` mp_tac >> simp[]) >>
  metis_tac[]
QED

Theorem fmp_prune_layout_steps:
  o1_fn_shape ctx0 fn /\ wf_ssa fn /\ fmp_prune_layout fn fn' D keep edit /\
  ((fn' = fn /\ D = {} /\ keep = (\q i. T) /\ edit = (\q. I)) \/
   ?param root removed.
     fn_hidden_fmp_param fn = SOME param /\
     param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
     fmp_prune_dead_chain fn root = SOME removed /\
     D = set (fmp_prune_chain_vars fn root) /\
     keep = (\q. fmp_prune_keep (q = 0) param removed) /\
     edit = (\q. fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))) /\
     (!q. q < LENGTH fn.fn_blocks ==>
       EL q fn'.fn_blocks =
         fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn))
           param removed (EL q fn.fn_blocks))) /\
  (!q i idx s t.
     q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
     MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] /\
     fmp_prune_params_rel fn fn' s t ==>
     w2n idx < LENGTH s.vs_params /\
     (keep q i ==> w2n idx < LENGTH t.vs_params /\
                   EL (w2n idx) s.vs_params = EL (w2n idx) t.vs_params)) ==>
  fmp_prune_block_steps fn fn' D keep edit
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_layout_steps_at))
QED

(* At a raw block entry the source predecessor supplies all PHI reads;
   only the retained PHIs have counterparts in the target. *)
Theorem fmp_prune_pair_enter_at:
  o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\
  fmp_prune_layout fn fn' D keep edit /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  fmp_prune_raw_ready fn s /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  ?s_phi t_phi u v.
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
    eval_phis s b.bb_instructions = OK s_phi /\
    eval_phis t b'.bb_instructions = OK t_phi /\
    u = s_phi with vs_inst_idx := phi_prefix_length b.bb_instructions /\
    v = t_phi with vs_inst_idx := phi_prefix_length b'.bb_instructions /\
    enters_block fn s u /\ enters_block fn' t v /\
    u.vs_inst_idx = phi_prefix_length b.bb_instructions /\
    v.vs_inst_idx = phi_prefix_length b'.bb_instructions /\
    v.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE u.vs_inst_idx b.bb_instructions)) /\
    u.vs_inst_idx < LENGTH b.bb_instructions /\
    v.vs_inst_idx < LENGTH b'.bb_instructions /\
    b.bb_label = u.vs_current_bb /\ b'.bb_label = v.vs_current_bb /\
    fn_reachable fn u.vs_current_bb /\ sue_boundary_defined fn b u.vs_inst_idx u /\
    u.vs_params = s.vs_params /\ v.vs_params = t.vs_params /\
    fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v
Proof
  strip_tac >>
  `wf_function fn` by metis_tac[fmp_prune_shape_fields] >>
  `MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[fmp_prune_step_rel_def] >>
  qpat_assum `b' = EL q fn'.fn_blocks`
    (fn eq => drule_all_then (strip_assume_tac o REWRITE_RULE [SYM eq])
               fmp_prune_layout_at) >>
  `MEM b' fn'.fn_blocks` by metis_tac[EL_MEM] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME b'` by metis_tac[wf_lookup_block] >>
  `bb_well_formed b /\ bb_well_formed b'` by metis_tac[wf_function_bb_well_formed] >>
  `!i j. i < j /\ j < LENGTH b.bb_instructions /\
         (EL j b.bb_instructions).inst_opcode = PHI ==>
         (EL i b.bb_instructions).inst_opcode = PHI` by
    (qpat_assum `bb_well_formed b`
       (ACCEPT_TAC o cj 4 o REWRITE_RULE [bb_well_formed_def])) >>
  drule_all_then (qx_choose_then `s_phi` assume_tac) fmp_prune_ready_phis_at >>
  `?t_phi. eval_phis t b'.bb_instructions = OK t_phi /\
           fmp_prune_step_rel fn D s_phi t_phi /\
           s_phi.vs_params = s.vs_params /\ t_phi.vs_params = t.vs_params` by
    (qpat_assum `b'.bb_instructions = _` (pure_once_rewrite_tac o single) >>
     irule fmp_prune_eval_phis_pair >>
     simp[] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  `phi_prefix_length b'.bb_instructions =
   LENGTH (FILTER (keep q) (TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions))` by
    (qpat_assum `b'.bb_instructions = _` (pure_once_rewrite_tac o single) >>
     irule fmp_prune_phi_prefix_index >> metis_tac[]) >>
  `fn_reachable fn s.vs_current_bb /\ strict_dom_vars_defined fn s` by
    fs[fmp_prune_raw_ready_def] >>
  drule_all_then assume_tac sue_boundary_defined_phis >>
  qpat_x_assum `b = EL q fn.fn_blocks` kall_tac >>
  qpat_x_assum `b' = EL q fn'.fn_blocks` kall_tac >>
  qpat_x_assum `b'.bb_instructions = _` kall_tac >>
  `phi_prefix_length b.bb_instructions < LENGTH b.bb_instructions /\
   phi_prefix_length b'.bb_instructions < LENGTH b'.bb_instructions` by
    metis_tac[phi_prefix_length_lt_wf] >>
  qexistsl_tac [`s_phi`, `t_phi`,
    `s_phi with vs_inst_idx := phi_prefix_length b.bb_instructions`,
    `t_phi with vs_inst_idx := phi_prefix_length b'.bb_instructions`] >>
  `s_phi.vs_current_bb = s.vs_current_bb /\ t_phi.vs_current_bb = t.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `fn_reachable fn t.vs_current_bb` by metis_tac[] >>
  simp[fmp_prune_step_rel_set_index] >>
  rpt conj_tac
  >- (pure_rewrite_tac[enters_block_def] >> qexistsl_tac [`b`, `s_phi`] >> simp[])
  >- (pure_rewrite_tac[enters_block_def] >> qexistsl_tac [`b'`, `t_phi`] >> simp[]) >>
  fs[fmp_prune_params_rel_def]
QED

Theorem fmp_prune_pair_enter:
  o1_fn_shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\
  fmp_prune_layout fn fn' D keep edit /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  fmp_prune_raw_ready fn s /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  ?s_phi t_phi u v.
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
    eval_phis s b.bb_instructions = OK s_phi /\
    eval_phis t b'.bb_instructions = OK t_phi /\
    u = s_phi with vs_inst_idx := phi_prefix_length b.bb_instructions /\
    v = t_phi with vs_inst_idx := phi_prefix_length b'.bb_instructions /\
    enters_block fn s u /\ enters_block fn' t v /\
    u.vs_inst_idx = phi_prefix_length b.bb_instructions /\
    v.vs_inst_idx = phi_prefix_length b'.bb_instructions /\
    v.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE u.vs_inst_idx b.bb_instructions)) /\
    u.vs_inst_idx < LENGTH b.bb_instructions /\
    v.vs_inst_idx < LENGTH b'.bb_instructions /\
    b.bb_label = u.vs_current_bb /\ b'.bb_label = v.vs_current_bb /\
    fn_reachable fn u.vs_current_bb /\ sue_boundary_defined fn b u.vs_inst_idx u /\
    u.vs_params = s.vs_params /\ v.vs_params = t.vs_params /\
    fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_pair_enter_at))
QED

(* Compose parallel PHI entry with execution of the non-PHI suffix. *)
Triviality fmp_prune_run_block_pair:
  o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  fmp_prune_raw_ready fn s /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
  lift_result
    (\u v. fmp_prune_raw_ready fn u /\
           fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v)
    (\u v. execution_frame (fmp_prune_normalize u) =
           execution_frame (fmp_prune_normalize v))
    (\u v. execution_frame (fmp_prune_normalize u) =
           execution_frame (fmp_prune_normalize v))
    (run_block fuel ctx b s) (run_block fuel ctx b' t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac fmp_prune_pair_enter_at >>
  `wf_function fn /\ fn_inst_wf fn` by metis_tac[fmp_prune_shape_fields] >>
  `run_block fuel ctx b s = exec_block fuel ctx b u /\
   run_block fuel ctx b' t = exec_block fuel ctx b' v` by simp[run_block_def] >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qpat_x_assum `run_block fuel ctx b s = _` (pure_once_rewrite_tac o single) >>
  qpat_x_assum `run_block fuel ctx b' t = _` (pure_once_rewrite_tac o single) >>
  irule fmp_prune_exec_suffix >> simp[] >>
  qexistsl_tac [`edit`, `keep`, `q`] >> simp[]
QED

(* Consume one unit of fuel per block, even when its instruction counts differ. *)
Triviality fmp_prune_run_blocks_pair:
  o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit ==>
  !fuel s t.
    fmp_prune_raw_ready fn s /\
    fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
    ((?e e'. run_blocks fuel ctx fn s = Error e /\
             run_blocks fuel ctx fn' t = Error e') \/
    frame_result_rel
      (exec_result_map fmp_prune_normalize (run_blocks fuel ctx fn s))
      (exec_result_map fmp_prune_normalize (run_blocks fuel ctx fn' t)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Induct
  >- simp[run_blocks_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (fs[fmp_prune_raw_ready_def] >>
      metis_tac[fn_reachable_has_block, fmp_prune_shape_fields, optionTheory.NOT_NONE_SOME]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` >>
  drule_then (strip_assume_tac o REWRITE_RULE [MEM_EL]) lookup_block_MEM >>
  rename1 `b = EL q fn.fn_blocks` >>
  qabbrev_tac `b' = EL q fn'.fn_blocks` >>
  `b' = EL q fn'.fn_blocks` by simp[Abbr `b'`] >>
  drule_all_then (qspec_then `fuel` strip_assume_tac) fmp_prune_run_block_pair >>
  qpat_x_assum `b = EL q _` kall_tac >>
  qpat_x_assum `b' = EL q _` kall_tac >>
  qpat_x_assum `Abbrev (b' = _)` kall_tac >>
  qpat_x_assum `fmp_prune_step_rel fn D s t` kall_tac >>
  pure_once_rewrite_tac[run_blocks_unfold] >> simp[] >>
  Cases_on `run_block fuel ctx b s` >> Cases_on `run_block fuel ctx b' t` >>
  gvs[lift_result_def]
  >- (rename1 `fmp_prune_step_rel fn D next_src next_tgt` >>
      drule_then assume_tac fmp_prune_step_rel_halted >>
      Cases_on `next_src.vs_halted`
      >- fs[exec_result_map_def, frame_result_rel_def, fmp_prune_step_rel_def] >>
      fs[] >> first_x_assum irule >> simp[]) >>
  fs[exec_result_map_def, frame_result_rel_def]
QED

(* Select the identity or deletion layout and instantiate its step rules. *)
Theorem fmp_prune_function_steps_at:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape_at shape ctx fn /\
  param_layout_ok fn /\ wf_ssa fn ==>
  ?D keep edit. fmp_prune_layout fn fn' D keep edit /\
                fmp_prune_block_steps fn fn' D keep edit /\ wf_function fn'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function fn` by metis_tac[fmp_prune_shape_fields] >>
  drule_all_then (qx_choose_then `D` (qx_choose_then `keep` (qx_choose_then `edit`
    (map_every assume_tac o CONJUNCTS)))) fmp_prune_function_layout_at >>
  drule_all_then assume_tac fmp_prune_layout_steps_at >>
  qexistsl_tac [`D`, `keep`, `edit`] >> simp[]
QED

Theorem fmp_prune_function_steps:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape ctx fn /\
  canonical_param_prefix fn /\ wf_ssa fn ==>
  ?D keep edit. fmp_prune_layout fn fn' D keep edit /\
                fmp_prune_block_steps fn fn' D keep edit /\ wf_function fn'
Proof
  strip_tac >> drule_then assume_tac canonical_param_prefix_param_layout_ok >>
  mp_tac (PURE_REWRITE_RULE [cj 1 o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_function_steps_at)) >>
  asm_rewrite_tac[]
QED

Theorem fmp_prune_fn_sim_at:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape_at shape ctx fn /\
  param_layout_ok fn /\ wf_ssa fn /\
  fn_entry_state fn s /\ fn_entry_state fn' t /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn {} s t ==>
  ((?e e'. run_blocks fuel ctx fn s = Error e /\
           run_blocks fuel ctx fn' t = Error e') \/
  frame_result_rel
    (exec_result_map fmp_prune_normalize (run_blocks fuel ctx fn s))
    (exec_result_map fmp_prune_normalize (run_blocks fuel ctx fn' t)))
Proof
  strip_tac >> drule_all_then strip_assume_tac fmp_prune_function_steps_at >>
  `fmp_prune_raw_ready fn s` by
    (irule fmp_prune_raw_ready_entry >> metis_tac[fmp_prune_shape_fields]) >>
  `fmp_prune_step_rel fn D s t` by fs[fmp_prune_step_rel_def] >>
  irule fmp_prune_run_blocks_pair >> simp[] >>
  conj_tac >- metis_tac[] >> qexistsl_tac [`D`, `edit`, `keep`] >> simp[]
QED

Theorem fmp_prune_fn_sim:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape ctx fn /\
  canonical_param_prefix fn /\ wf_ssa fn /\
  fn_entry_state fn s /\ fn_entry_state fn' t /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn {} s t /\
  terminates (run_blocks fuel ctx fn s) ==>
  frame_result_rel
    (exec_result_map fmp_prune_normalize (run_blocks fuel ctx fn s))
    (exec_result_map fmp_prune_normalize (run_blocks fuel ctx fn' t))
Proof
  strip_tac >> drule_then assume_tac canonical_param_prefix_param_layout_ok >>
  mp_tac (PURE_REWRITE_RULE [cj 1 o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_fn_sim_at)) >>
  asm_rewrite_tac[] >> strip_tac >> fs[terminates_def]
QED

Triviality fmp_prune_kept_mem_obs:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  j.inst_opcode = i.inst_opcode /\ (i.inst_opcode <> RETPC_PARAM ==> j = i) /\
  fmp_prune_step_rel fn ignored s t ==>
  mem_corr i s j t
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas /\
   t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_gas_readings = s.vs_gas_readings /\
   t.vs_fmp = s.vs_fmp /\ t.vs_call_entry_fmp = s.vs_call_entry_fmp` by
    metis_tac[fmp_prune_step_fields] >>
  simp[mem_corr_def] >>
  Cases_on `MEM i.inst_opcode [ASSIGN; RET; RETFMP; RETPC_PARAM]`
  >- (qpat_x_assum `MEM _ [ASSIGN; RET; RETFMP; RETPC_PARAM]` mp_tac >>
      simp[] >> strip_tac >>
      simp[unitTransformDefsTheory.dalloca_no_wrap_def,
           unitMemInvTheory.inst_mem_ranges_def, source_memory_read_ranges_def,
           codegenRelTheory.source_memory_write_ranges_def]) >>
  `j = i` by fs[] >> gvs[] >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> irule fmp_prune_observed_operand >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (simp[unitTransformDefsTheory.dalloca_no_wrap_def] >>
      rpt strip_tac >> metis_tac[MEM]) >>
  disj2_tac >> irule supply_inst_mem_ranges_cong >> simp[]
QED

(* Layout may rewrite the literal index of a retained RETPC_PARAM. That
   instruction observes neither memory nor an internal call. *)
Theorem fmp_prune_kept_observations_at:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  j.inst_opcode = i.inst_opcode /\ (i.inst_opcode <> RETPC_PARAM ==> j = i) /\
  fmp_prune_step_rel fn ignored s t ==>
  mem_corr i s j t /\
  call_corr i (fmp_prune_normalize s) j (fmp_prune_normalize t)
Proof
  strip_tac >> conj_tac >- metis_tac[fmp_prune_kept_mem_obs] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (`j = i` by fs[] >> gvs[] >>
      asm_simp_tac std_ss [call_corr_def] >>
      conj_tac >- metis_tac[fmp_prune_step_rel_def] >>
      `?nm ops. i.inst_operands = Label nm :: ops` by fs[inst_wf_def] >>
      simp[decode_invoke_def, fmp_prune_normalize_def,
           fmp_prune_eval_operands_param_update] >>
      sym_tac >> irule fmp_prune_observed_operands >>
      qexistsl_tac [`fn`, `i`, `ignored`] >> fs[] >> metis_tac[]) >>
  simp[call_corr_def]
QED

Theorem fmp_prune_kept_observations:
  fn_shape_ok fn /\ MEM i (fn_insts fn) /\ inst_wf i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN ignored) /\
  j.inst_opcode = i.inst_opcode /\ (i.inst_opcode <> RETPC_PARAM ==> j = i) /\
  fmp_prune_step_rel fn ignored s t ==>
  mem_corr i s j t /\
  call_corr i (fmp_prune_normalize s) j (fmp_prune_normalize t)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [cj 1 o2UnitShapeDefsTheory.fn_shape_ok_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_kept_observations_at))
QED

(* Backward replay retains a source cursor at the kept target instruction. *)
Definition fmp_prune_reached_pair_def[local]:
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit i' t <=>
    ?q b b' i s.
      q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
      s.vs_inst_idx < LENGTH b.bb_instructions /\
      i = EL s.vs_inst_idx b.bb_instructions /\ keep q i /\
      t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE s.vs_inst_idx b.bb_instructions)) /\
      i' = edit q i /\ i'.inst_id = i.inst_id /\ i'.inst_opcode = i.inst_opcode /\
      frame_reach ctx fn s0 i s /\
      fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t
End

Triviality fmp_prune_replay_scan:
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
  wf_function fn /\ wf_function fn' /\ fn_inst_wf fn /\ fn_entry_state fn s0 /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  b.bb_label = s.vs_current_bb /\ s.vs_inst_idx < LENGTH b.bb_instructions /\
  frame_reach ctx fn s0 (EL s.vs_inst_idx b.bb_instructions) s /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\ active_inst fn' i' t /\
  t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE s.vs_inst_idx b.bb_instructions)) /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit i' t
Proof
  strip_tac >>
  `t.vs_inst_idx < LENGTH b'.bb_instructions /\
   EL t.vs_inst_idx b'.bb_instructions = i'` by
    (drule_all_then strip_assume_tac loadElimOccurrenceTheory.le_active_inst_lookup >>
     gvs[]) >>
  mp_tac (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_reach_next_kept) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC))) >>
  disch_then (qx_choose_then `k` (qx_choose_then `u`
    (qx_choose_then `i` strip_assume_tac))) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME b` by
    (`u.vs_current_bb = t.vs_current_bb /\ s.vs_current_bb = t.vs_current_bb` by
       fs[fmp_prune_step_rel_def] >>
     metis_tac[wf_lookup_block, EL_MEM]) >>
  pure_rewrite_tac[fmp_prune_reached_pair_def] >>
  qexistsl_tac [`q`, `b`, `b'`, `i`, `u`] >> simp[] >> metis_tac[]
QED

(* Entry from either the initial state or a taken terminator. *)
Triviality fmp_prune_replay_enter:
  o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\ fn_entry_state fn s0 /\
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
  fmp_prune_raw_ready fn s /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t /\
  enters_block fn' t v /\ active_inst fn' i' v /\
  (!i u. enters_block fn s u /\ active_inst fn i u ==> frame_reach ctx fn s0 i u) ==>
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit i' v
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by metis_tac[fmp_prune_shape_fields] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[fmp_prune_step_rel_def] >>
  `?b'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME b'` by fs[enters_block_def] >>
  `?q. q < LENGTH fn'.fn_blocks /\ b' = EL q fn'.fn_blocks` by
    metis_tac[lookup_block_MEM, MEM_EL] >>
  `b'.bb_label = t.vs_current_bb` by metis_tac[lookup_block_label] >>
  `q < LENGTH fn.fn_blocks /\ (EL q fn.fn_blocks).bb_label = b'.bb_label` by
    (fs[fmp_prune_layout_def] >> metis_tac[]) >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME (EL q fn.fn_blocks)` by
    metis_tac[wf_lookup_block, EL_MEM] >>
  qabbrev_tac `b = EL q fn.fn_blocks` >>
  `b = EL q fn.fn_blocks` by simp[Abbr `b`] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` by fs[Abbr `b`] >>
  drule_all_then (qx_choose_then `s_phi` (qx_choose_then `t_phi`
    (qx_choose_then `u` (qx_choose_then `paired` strip_assume_tac)))) fmp_prune_pair_enter_at >>
  `v = paired` by
    (qpat_x_assum `enters_block fn' t v`
       (qx_choose_then `entered_bb` (qx_choose_then `entered_phi` strip_assume_tac) o
        REWRITE_RULE [enters_block_def]) >>
     `entered_bb = b'` by metis_tac[optionTheory.SOME_11] >>
     `entered_phi = t_phi` by metis_tac[cj 1 exec_result_11] >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `u = _ with vs_inst_idx := _` kall_tac >>
  qpat_x_assum `paired = _ with vs_inst_idx := _` kall_tac >>
  qpat_x_assum `v = paired` SUBST_ALL_TAC >>
  `active_inst fn (EL u.vs_inst_idx b.bb_instructions) u` by
    (pure_rewrite_tac[active_inst_def] >> qexists_tac `b` >>
     conj_tac >- metis_tac[EL_MEM] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >> REFL_TAC) >>
  `frame_reach ctx fn s0 (EL u.vs_inst_idx b.bb_instructions) u` by
    (first_x_assum irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `lookup_block paired.vs_current_bb fn'.fn_blocks = SOME b'` by
    metis_tac[wf_lookup_block, lookup_block_MEM] >>
  irule fmp_prune_replay_scan >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`b`, `b'`, `q`, `u`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Once the target step succeeds, the retained source instruction has a
   successful step with the same fuel and preserves the entry-slot relation. *)
Triviality fmp_prune_replay_ok:
  fmp_prune_block_steps fn fn' D keep edit /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_state fn s0 /\ frame_reach ctx fn s0 i s /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  s.vs_inst_idx < LENGTH b.bb_instructions /\ i = EL s.vs_inst_idx b.bb_instructions /\
  keep q i /\ fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t /\
  step_inst fuel ctx (edit q i) t = OK v ==>
  ?u. step_inst fuel ctx i s = OK u /\ fmp_prune_params_rel fn fn' u v /\
      fmp_prune_step_rel fn D u v
Proof
  strip_tac >>
  `MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule_all_then strip_assume_tac
    (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
      (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_frame_cursor)) >>
  drule_all_then (qspecl_then [`fuel`, `ctx`] mp_tac)
    (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_block_step_at) >>
  qpat_assum `b = EL q fn.fn_blocks` (pure_rewrite_tac o single o SYM) >>
  qpat_assum `i = EL s.vs_inst_idx b.bb_instructions` (pure_rewrite_tac o single o SYM) >>
  qpat_assum `keep q i` (fn h => pure_rewrite_tac [h, COND_CLAUSES]) >>
  qpat_assum `step_inst fuel ctx (edit q i) t = OK v` (pure_rewrite_tac o single) >>
  Cases_on `step_inst fuel ctx i s` >>
  simp_tac std_ss [lift_result_def, fmp_prune_params_rel_def] >> fs[fmp_prune_params_rel_def]
QED

Triviality fmp_prune_replay_next:
  wf_function fn /\ wf_function fn' /\ fn_inst_wf fn /\ fn_entry_state fn s0 /\
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit i' t /\
  ~is_terminator i'.inst_opcode /\ step_inst fuel ctx i' t = OK v /\
  active_inst fn' j' (v with vs_inst_idx := SUC t.vs_inst_idx) ==>
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit j' (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> qpat_x_assum `fmp_prune_reached_pair _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_prune_reached_pair_def]) >>
  `~is_terminator i.inst_opcode /\ step_inst fuel ctx (edit q i) t = OK v` by
    (conj_tac >- metis_tac[] >>
     qpat_assum `i' = edit q i` (pure_rewrite_tac o single o SYM) >> first_assum ACCEPT_TAC) >>
  drule_all_then (qx_choose_then `u` strip_assume_tac) fmp_prune_replay_ok >>
  `MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule_all_then strip_assume_tac
    (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
      (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_frame_next)) >>
  `lookup_block v.vs_current_bb fn'.fn_blocks = SOME b'` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `SUC t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE (SUC s.vs_inst_idx) b.bb_instructions))` by
    (mp_tac (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_project_index) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     pure_rewrite_tac[LET_THM] >> metis_tac[]) >>
  irule fmp_prune_replay_scan >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`b`, `b'`, `q`, `u with vs_inst_idx := SUC s.vs_inst_idx`] >>
  simp_tac std_ss [venom_state_accfupds, combinTheory.K_THM, fmp_prune_step_rel_set_index] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `fmp_prune_params_rel fn fn' u v` mp_tac >>
  simp_tac std_ss [fmp_prune_params_rel_def, venom_state_accfupds]
QED

Triviality fmp_prune_replay_block:
  o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\ fn_entry_state fn s0 /\
  fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit i' t /\
  is_terminator i'.inst_opcode /\ step_inst fuel ctx i' t = OK v /\ ~v.vs_halted /\
  enters_block fn' v w /\ active_inst fn' j' w ==>
  fmp_prune_reached_pair ctx fn fn' s0 D keep edit j' w
Proof
  strip_tac >> qpat_x_assum `fmp_prune_reached_pair _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_prune_reached_pair_def]) >>
  `wf_function fn /\ fn_inst_wf fn` by metis_tac[fmp_prune_shape_fields] >>
  `is_terminator i.inst_opcode /\ step_inst fuel ctx (edit q i) t = OK v` by
    (conj_tac >- metis_tac[] >>
     qpat_assum `i' = edit q i` (pure_rewrite_tac o single o SYM) >> first_assum ACCEPT_TAC) >>
  drule_all_then (qx_choose_then `u` strip_assume_tac) fmp_prune_replay_ok >>
  `~u.vs_halted` by metis_tac[fmp_prune_step_rel_halted] >>
  `MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb /\ EVERY inst_wf b.bb_instructions` by
    metis_tac[lookup_block_MEM, lookup_block_label, fn_inst_wf_def, EVERY_MEM] >>
  drule_all_then strip_assume_tac
    (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
      (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_frame_cursor)) >>
  `fmp_prune_raw_ready fn u` by
    (irule fmp_prune_raw_ready_exit >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`b`, `ctx`, `fuel`, `i`, `s.vs_inst_idx`, `s`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule fmp_prune_replay_enter >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[] >>
  qexistsl_tac [`u`, `v`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >> irule (cj 3 frame_reach_rules) >> metis_tac[]
QED

Triviality fmp_prune_replay_target:
  !ctx fn' t0 i' t. frame_reach ctx fn' t0 i' t ==>
  !fn s0 D keep edit.
    o1_fn_shape_at shape ctx fn /\ wf_ssa fn /\ wf_function fn' /\ fn_entry_state fn s0 /\
    fmp_prune_layout fn fn' D keep edit /\ fmp_prune_block_steps fn fn' D keep edit /\
    fmp_prune_params_rel fn fn' s0 t0 /\ fmp_prune_step_rel fn D s0 t0 ==>
    fmp_prune_reached_pair ctx fn fn' s0 D keep edit i' t
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac
  >- (rpt strip_tac >> irule fmp_prune_replay_enter >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- metis_tac[] >>
      qexistsl_tac [`s0`, `t0`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      metis_tac[cj 1 frame_reach_rules, fmp_prune_raw_ready_entry, fmp_prune_shape_fields])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      irule fmp_prune_replay_next >> metis_tac[fmp_prune_shape_fields]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  irule fmp_prune_replay_block >> metis_tac[]
QED

Theorem fmp_prune_frame_sim_at:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape_at shape ctx fn /\
  param_layout_ok fn /\ wf_ssa fn /\ fn_pseudos_prefix fn /\
  fn_entry_state fn s0 /\ fn_entry_state fn' t0 /\
  fmp_prune_params_rel fn fn' s0 t0 /\ fmp_prune_step_rel fn {} s0 t0 /\
  frame_reach ctx fn' t0 i' t ==>
  ?i s. frame_reach ctx fn s0 i s /\
        i'.inst_id = i.inst_id /\ i'.inst_opcode = i.inst_opcode /\
        (in_revert_forward fn s <=> in_revert_forward fn' t) /\
        mem_corr i s i' t /\
        call_corr i (fmp_prune_normalize s) i' (fmp_prune_normalize t)
Proof
  strip_tac >> `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn /\ no_dret fn` by
    metis_tac[fmp_prune_shape_fields] >>
  drule_all_then (qx_choose_then `D` (qx_choose_then `keep` (qx_choose_then `edit`
    (map_every assume_tac o CONJUNCTS)))) fmp_prune_function_layout_at >>
  drule_all_then assume_tac fmp_prune_layout_steps_at >>
  `fmp_prune_step_rel fn D s0 t0` by fs[fmp_prune_step_rel_def] >>
  drule_then (qspecl_then [`shape`, `fn`, `s0`, `D`, `keep`, `edit`] mp_tac) fmp_prune_replay_target >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (strip_assume_tac o REWRITE_RULE [fmp_prune_reached_pair_def]) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[fmp_prune_step_rel_def] >>
  `MEM b fn.fn_blocks /\ MEM i b.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  `inst_wf i /\ i.inst_opcode <> DRET` by
    metis_tac[fn_inst_wf_def, EVERY_MEM, dretDesugarDefsTheory.no_dret_def] >>
  `b.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  drule_all_then strip_assume_tac
    (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
      (Q.INST [`j` |-> `s.vs_inst_idx`] fmp_prune_frame_cursor)) >>
  `(i.inst_opcode <> RETPC_PARAM ==> i' = i) /\
   (!v. MEM (Var v) i.inst_operands ==> v NOTIN D)` by
    (drule_all_then (drule_then strip_assume_tac o cj 4) fmp_prune_layout_at >>
     metis_tac[]) >>
  qexistsl_tac [`i`, `s`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (mp_tac fmp_prune_layout_revert_forward >>
      (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])) >>
      disch_then ACCEPT_TAC) >>
  drule_all_then strip_assume_tac fmp_prune_kept_observations_at >> first_assum ACCEPT_TAC
QED

Theorem fmp_prune_frame_sim:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape ctx fn /\
  canonical_param_prefix fn /\ wf_ssa fn /\ fn_pseudos_prefix fn /\
  fn_entry_state fn s0 /\ fn_entry_state fn' t0 /\
  fmp_prune_params_rel fn fn' s0 t0 /\ fmp_prune_step_rel fn {} s0 t0 /\
  frame_reach ctx fn' t0 i' t ==>
  ?i s. frame_reach ctx fn s0 i s /\
        i'.inst_id = i.inst_id /\ i'.inst_opcode = i.inst_opcode /\
        (in_revert_forward fn s <=> in_revert_forward fn' t) /\
        mem_corr i s i' t /\
        call_corr i (fmp_prune_normalize s) i' (fmp_prune_normalize t)
Proof
  strip_tac >> drule_then assume_tac canonical_param_prefix_param_layout_ok >>
  mp_tac (PURE_REWRITE_RULE [cj 1 o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_frame_sim_at)) >>
  asm_rewrite_tac[]
QED

(* Retained instructions have the same event, including the callee trace. *)
Triviality fmp_prune_event_step:
  fn_shape_ok_at shape fn /\ MEM i (fn_insts fn) /\
  j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id /\
  (i.inst_opcode <> RETPC_PARAM ==> j = i) /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN D) /\
  fmp_prune_step_rel fn D s t ==>
  gas_events_step fuel ctx owner j t = gas_events_step fuel ctx owner i s
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE` >-
    (`j = i` by fs[] >> gvs[] >>
     simp[gas_events_step_def] >>
     Cases_on `decode_invoke i` >> simp[] >>
     rename1 `decode_invoke i = SOME call` >> Cases_on `call` >> simp[] >>
     rename1 `decode_invoke i = SOME (nm,ops)` >>
     `i.inst_operands = Label nm :: ops` by fs[decode_invoke_def, AllCaseEqs()] >>
     `eval_operands ops s = eval_operands ops t` by
       (irule fmp_prune_observed_operands >> qexistsl_tac [`fn`,`i`,`D`] >>
        fs[] >> metis_tac[]) >>
     simp[] >> Cases_on `eval_operands ops t` >> simp[] >>
     Cases_on `lookup_function nm ctx.ctx_functions` >> simp[] >>
     metis_tac[fmp_prune_setup_callee, fmp_prune_step_rel_def]) >>
  simp[gas_events_step_def]
QED

Triviality fmp_prune_event_suffix:
  fmp_prune_layout fn fn' D keep edit /\
  fmp_prune_block_steps fn fn' D keep edit /\
  wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn /\
  (!q i. q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
         ~keep q i ==> i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) /\
  q < LENGTH fn.fn_blocks /\ b = EL q fn.fn_blocks /\ b' = EL q fn'.fn_blocks /\
  b.bb_label = s.vs_current_bb /\ fn_reachable fn s.vs_current_bb /\
  phi_prefix_length b.bb_instructions <= j /\ j < LENGTH b.bb_instructions /\
  sue_boundary_defined fn b j s /\ s.vs_inst_idx = j /\
  t.vs_inst_idx = LENGTH (FILTER (keep q) (TAKE j b.bb_instructions)) /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn D s t ==>
  gas_events_block fuel ctx owner b' t = gas_events_block fuel ctx owner b s
Proof
  qid_spec_tac `t` >> qid_spec_tac `s` >>
  completeInduct_on `LENGTH b.bb_instructions - j` >> rpt strip_tac >>
  qabbrev_tac `rank = \k. LENGTH (FILTER (keep q) (TAKE k b.bb_instructions))` >>
  qabbrev_tac `i = EL j b.bb_instructions` >>
  `MEM b fn.fn_blocks` by fs[EL_MEM] >>
  `i = EL j b.bb_instructions` by simp[Abbr `i`] >>
  drule_all_then strip_assume_tac fmp_prune_suffix_instruction >>
  `t.vs_inst_idx = rank j` by gvs[Abbr `rank`] >>
  `get_instruction b s.vs_inst_idx = SOME i` by gvs[] >>
  `!u v. step_inst fuel ctx i s = OK u /\ ~is_terminator i.inst_opcode /\
         v.vs_inst_idx = rank (SUC j) /\
         fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v ==>
         gas_events_block fuel ctx owner b' v =
         gas_events_block fuel ctx owner b (u with vs_inst_idx := SUC j)` by
    (qx_gen_tac `u` >> qx_gen_tac `target` >> strip_tac >>
     drule_all fmp_prune_suffix_next >> strip_tac >>
     qpat_x_assum `!m. m < _ ==> _` (qspec_then `LENGTH b.bb_instructions - SUC j` mp_tac) >>
     (impl_tac >- decide_tac) >> disch_then (qspecl_then [`b`, `SUC j`] mp_tac) >>
     simp[] >> disch_then irule >>
     qpat_x_assum `b = EL q _` (pure_once_rewrite_tac o single o SYM) >>
     fs[fmp_prune_step_rel_set_index, fmp_prune_params_rel_def] >>
     TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
  `if keep q i then
     rank j < LENGTH b'.bb_instructions /\
     EL (rank j) b'.bb_instructions = edit q i /\ rank (SUC j) = SUC (rank j)
   else rank (SUC j) = rank j` by
    (drule_all fmp_prune_project_index >> simp[Abbr `rank`, Abbr `i`]) >>
  qpat_x_assum `!m. m < _ ==> _` kall_tac >>
  drule_all_then (drule_then strip_assume_tac o cj 4) fmp_prune_layout_at >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all_then (qspecl_then [`fuel`, `ctx`] mp_tac) fmp_prune_block_step_at >>
  `~keep q i ==> i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by metis_tac[] >>
  qpat_x_assum `b = EL q _` (pure_once_rewrite_tac o single o SYM) >>
  qpat_x_assum `i = EL j b.bb_instructions` (pure_once_rewrite_tac o single o SYM) >>
  `EL j b.bb_instructions = i` by simp[Abbr `i`] >>
  qpat_x_assum `b' = EL q fn'.fn_blocks` kall_tac >>
  Cases_on `keep q i` >> FULL_SIMP_TAC bool_ss [] >> strip_tac
  >- (`get_instruction b' t.vs_inst_idx = SOME (edit q i)` by simp[get_instruction_def] >>
      `gas_events_step fuel ctx owner (edit q i) t = gas_events_step fuel ctx owner i s` by
        (irule fmp_prune_event_step >> metis_tac[]) >>
      CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >>
      CONV_TAC (RHS_CONV (REWR_CONV gas_events_block_def)) >> simp[] >>
      Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx (edit q i) t` >>
      gvs[lift_result_def] >>
      IF_CASES_TAC >> simp[] >>
      first_x_assum irule >> simp[fmp_prune_step_rel_set_index] >> fs[fmp_prune_params_rel_def]) >>
  `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by metis_tac[] >>
  CONV_TAC (RHS_CONV (REWR_CONV gas_events_block_def)) >>
  simp[gas_events_step_def] >>
  first_x_assum irule >> simp[] >> fs[fmp_prune_params_rel_def]
QED

Theorem fmp_prune_events:
  fmp_prune_function fn = SOME fn' /\ o1_fn_shape_at shape ctx fn /\
  param_layout_ok fn /\ wf_ssa fn /\
  fn_entry_state fn s /\ fn_entry_state fn' t /\
  fmp_prune_params_rel fn fn' s t /\ fmp_prune_step_rel fn {} s t ==>
  gas_events_blocks fuel ctx fn' t = gas_events_blocks fuel ctx fn s
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn` by
    metis_tac[fmp_prune_shape_fields] >>
  `fn'.fn_name = fn.fn_name` by
    (drule fmp_prune_function_cases >> strip_tac >> gvs[] >>
     Cases_on `fn.fn_blocks` >> simp[fmpPruneDefsTheory.fmp_prune_delete_def]) >>
  drule_all_then (qx_choose_then `D` (qx_choose_then `keep` (qx_choose_then `edit`
    (map_every assume_tac o CONJUNCTS)))) fmp_prune_function_layout_at >>
  drule_all_then assume_tac fmp_prune_layout_steps_at >>
  `!q i. q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
     ~keep q i ==> i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
    (rpt gen_tac >>
     qpat_x_assum `_ \/ (?param root removed. _)` strip_assume_tac >> simp[] >>
     drule_then (strip_assume_tac o SRULE [EVERY_MEM]) fmp_prune_dead_outputs >>
     simp[fmp_prune_keep_def] >> rpt strip_tac >> gvs[] >>
     qpat_x_assum `!inst. MEM inst removed ==> _` (qspec_then `i` mp_tac) >> simp[]) >>
  `fmp_prune_raw_ready fn s` by metis_tac[fmp_prune_raw_ready_entry] >>
  `fmp_prune_step_rel fn D s t` by fs[fmp_prune_step_rel_def] >>
  mp_tac (Q.INST [`R` |-> `\u v. fmp_prune_raw_ready fn u /\
         fmp_prune_params_rel fn fn' u v /\ fmp_prune_step_rel fn D u v`,
      `f` |-> `fn`, `f'` |-> `fn'`, `X` |-> `ctx`, `X'` |-> `ctx`]
    gas_events_blocks_block_lockstep) >>
  simp_tac bool_ss [] >> impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     qx_gen_tac `n` >> qx_gen_tac `source` >> qx_gen_tac `target` >> strip_tac >>
     `?b. lookup_block source.vs_current_bb fn.fn_blocks = SOME b` by
       (fs[fmp_prune_raw_ready_def] >> metis_tac[fn_reachable_has_block]) >>
     drule_then (qx_choose_then `q` strip_assume_tac o REWRITE_RULE [MEM_EL]) lookup_block_MEM >>
     qabbrev_tac `b' = EL q fn'.fn_blocks` >>
     `b' = EL q fn'.fn_blocks` by simp[Abbr `b'`] >>
     drule_all_then (qx_choose_then `s_phi` (qx_choose_then `t_phi`
       (qx_choose_then `u` (qx_choose_then `v` (map_every assume_tac o CONJUNCTS)))))
       fmp_prune_pair_enter_at >>
     disj2_tac >> qexistsl_tac [`b`,`b'`] >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >-
       (qpat_x_assum `eval_phis source _ = _` (pure_once_rewrite_tac o single) >>
        qpat_x_assum `eval_phis target _ = _` (pure_once_rewrite_tac o single) >>
        simp_tac bool_ss [exec_result_case_def] >>
        qpat_x_assum `u = _ with vs_inst_idx := _` (fn th => pure_once_rewrite_tac[SYM th]) >>
        qpat_x_assum `v = _ with vs_inst_idx := _` (fn th => pure_once_rewrite_tac[SYM th]) >>
        irule fmp_prune_event_suffix >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`D`,`edit`,`fn`,`fn'`,`u.vs_inst_idx`,`keep`,`q`,`shape`] >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
     drule_all_then (qspec_then `n` (mp_tac o cj 2)) fmp_prune_run_block_pair >>
     Cases_on `run_block n ctx b source` >> Cases_on `run_block n ctx b' target` >>
     simp_tac (srw_ss()) [lift_result_def] >> strip_tac >>
     metis_tac[fmp_prune_step_rel_halted]) >>
  disch_then (qspecl_then [`fuel`,`s`,`t`] mp_tac) >> simp[]
QED
