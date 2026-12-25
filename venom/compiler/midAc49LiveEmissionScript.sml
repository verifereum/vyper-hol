Theory midAc49LiveEmission
Ancestors
  acMergeRuntimeProofs acChainProofs acLiveEmissionProofs acMergeCursorProofs acMergeStepProofs
  acBlockSimulationProofs acBlockTransformProofs acRuntimeInvariantDefs
  acMergeRuntimeDefs acMergeCursorDefs acMergeSimulationProofs assertCombinerDefs
  stateEquiv stateEquivProps venomExecSemantics venomExecProofs venomState venomInst
  dfgDefs analysisSimDefs basePtrProofs venomWf words list rich_list arithmetic finite_map pred_set

(* A successful source emission only needs the raw cursor certificate.
   Error and early Abort are handled by finite prefixes ending beforehand. *)
Theorem ac_live_successful_emission:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ ir_supply_covers_fn supply fn /\
  xs = DROP offset b.bb_instructions /\ n < LENGTH xs /\
  EVERY (\i. i.inst_opcode <> PHI) xs /\
  X = ac_fresh_vars supply fn /\ dfg = dfg_build_function fn /\
  ac_merge_cursor_laws xs dfg cs X su0 shape pending /\
  ac_merge_live X (ac_merge_runtime fn b offset) shape pending n mp su s t /\
  ac_merge_inst cs mp su (EL n xs) = (mp',out,su') /\
  step_inst fuel C (EL n xs) s = OK s' /\
  (out = [EL n xs] ==> ?t'. step_inst fuel C' (EL n xs) t = OK t' /\ state_equiv X s' t') ==>
  ?t'. run_insts fuel C' out t = OK t' /\
       ac_merge_live X (ac_merge_runtime fn b offset) shape pending (SUC n) mp' su' s' t'
Proof
  rpt strip_tac >>
  `shape (SUC n) mp' su' /\
   ac_merge_emission_form dfg X (EL n xs)
      (pending n mp su) (pending (SUC n) mp' su') out` by
    (fs[ac_merge_live_def, ac_merge_cursor_laws_def] >> metis_tac[]) >>
  `shape n mp su /\ ac_merge_runtime fn b offset n s /\ state_equiv X s t /\
   (!j p. pending n mp su = SOME (j,p) ==> eval_operand p t = SOME 0w)` by
    fs[ac_merge_live_def] >>
  `!v. MEM (Var v) (EL n xs).inst_operands ==> v NOTIN X` by
    (fs[ac_merge_cursor_laws_def] >> metis_tac[EL_MEM]) >>
  `!v. MEM v (EL n xs).inst_outputs ==> v NOTIN X` by
    (fs[ac_merge_cursor_laws_def] >> metis_tac[EL_MEM]) >>
  `LENGTH xs = LENGTH b.bb_instructions - offset` by metis_tac[LENGTH_DROP] >>
  `n + offset < LENGTH b.bb_instructions` by decide_tac >>
  `EL n xs = EL (n+offset) b.bb_instructions` by
    (qpat_x_assum `xs = DROP offset _` (SUBST1_TAC) >> simp[EL_DROP]) >>
  `(EL n xs).inst_opcode <> PHI` by fs[EVERY_EL] >>
  `ac_merge_runtime fn b offset (SUC n) s'` by
    (irule ac_merge_runtime_raw_step >> metis_tac[]) >>
  `!j p. pending n mp su = SOME (j,p) ==> ac_merge_operand_origin xs dfg X n p` by
    (qpat_x_assum `ac_merge_cursor_laws _ _ _ _ _ _ _` mp_tac >>
     simp[ac_merge_cursor_laws_def] >> metis_tac[]) >>
  `!c q v. ac_get_iszero_operand dfg {} c = SOME q /\ q = Var v ==> v NOTIN X` by
    metis_tac[ac_query_fresh_operand] >>
  fs[ac_merge_emission_form_def]
  >- suspend "unchanged"
  >- suspend "removed"
  >- suspend "equal"
  >> suspend "generated"
QED

Resume ac_live_successful_emission[unchanged]:
  qpat_x_assum `out = [_] ==> _` mp_tac >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  rename1 `step_inst fuel C' _ t = OK tt` >>
  qexists_tac `tt` >> simp[run_insts_def, ac_merge_live_def] >>
  rpt strip_tac >>
  `ac_merge_operand_origin xs dfg X n p` by
    metis_tac[] >>
  `eval_operand p tt = eval_operand p t` by
    (fs[ac_merge_operand_origin_def]
     >- (gvs[eval_operand_def] >> metis_tac[step_inst_preserves_lookup]) >>
     `MEM b fn.fn_blocks` by fs[ac_merge_runtime_raw] >>
     `n < LENGTH (DROP offset b.bb_instructions)` by simp[LENGTH_DROP] >>
     `step_inst fuel C' (EL n (DROP offset b.bb_instructions)) t = OK tt` by metis_tac[] >>
     `eval_operand p tt = eval_operand p t` by
       (irule ac_merge_runtime_prior_operand >>
        qexistsl [`a`,`b`,`c`,`C'`,`fn`,`fuel`,`n`,`offset`] >> gvs[]) >>
     metis_tac[]) >>
  metis_tac[]
QED

Resume ac_live_successful_emission[removed]:
  `?w. eval_operand q s = SOME w /\ eval_operand c s = SOME (bool_to_word (w = 0w))` by
    (irule ac_merge_runtime_query >> metis_tac[]) >>
  `eval_operand q t = SOME w` by
    metis_tac[eval_operand_equiv] >>
  `step_inst fuel C (EL n xs) s =
    if w = 0w then OK s else Abort Revert_abort (revert_state (set_returndata [] s))` by
    (irule ac_assert_predicate >> metis_tac[]) >>
  Cases_on `w = 0w` >> gvs[run_insts_def, ac_merge_live_def] >> metis_tac[]
QED

Resume ac_live_successful_emission[equal]:
  `?w. eval_operand q s = SOME w /\ eval_operand c s = SOME (bool_to_word (w = 0w))` by
    (irule ac_merge_runtime_query >> metis_tac[]) >>
  `step_inst fuel C (EL n xs) s =
    if w = 0w then OK s else Abort Revert_abort (revert_state (set_returndata [] s))` by
    (irule ac_assert_predicate >> metis_tac[]) >>
  Cases_on `w = 0w` >> gvs[] >>
  `eval_operand c t = SOME (bool_to_word T)` by metis_tac[eval_operand_equiv, MEM] >>
  `step_inst fuel C' (EL (n+offset) b.bb_instructions) t = OK t` by
    (irule step_assert_ok >> simp[bool_to_word_def] >> metis_tac[]) >>
  Cases_on `more` >> gvs[run_insts_def, ac_merge_live_def]
QED

Resume ac_live_successful_emission[generated]:
  `?w. eval_operand q s = SOME w /\ eval_operand c s = SOME (bool_to_word (w = 0w))` by
    (irule ac_merge_runtime_query >> metis_tac[]) >>
  `eval_operand q t = SOME w` by
    metis_tac[eval_operand_equiv] >>
  `eval_operand p t = SOME 0w` by metis_tac[] >>
  `step_inst fuel C (EL n xs) s =
    if w = 0w then OK s else Abort Revert_abort (revert_state (set_returndata [] s))` by
    (irule ac_assert_predicate >> metis_tac[]) >>
  Cases_on `w = 0w` >> gvs[] >>
  `state_equiv (ac_fresh_vars supply fn) s
    (update_var zv (bool_to_word T) (update_var ov 0w t))` by
    (mp_tac (Q.SPECL [`ac_fresh_vars supply fn`,`s`,`t`,`ov`,`zv`,`0w`,`0w`] ac_or_iszero_frame) >>
     simp[WORD_OR_CLAUSES]) >>
  `run_insts fuel C'
    [instruction oi OR [q;p] [ov] NONE NONE; instruction zi ISZERO [Var ov] [zv] NONE NONE] t =
    OK (update_var zv (bool_to_word T) (update_var ov 0w t))` by
    (qspecl_then [`fuel`,`C'`,`t`,`q`,`p`,`0w`,`0w`,`oi`,`ov`,`zi`,`zv`]
       mp_tac ac_or_iszero_prefix >> simp[WORD_OR_CLAUSES]) >>
  Cases_on `more` >> gvs[]
  >- simp[ac_merge_live_def, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  qexists_tac `update_var zv (bool_to_word T) (update_var ov 0w t)` >>
  simp[ac_merge_live_def, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  pure_rewrite_tac[run_insts_three] >>
  simp[run_insts_def, step_inst_non_invoke, step_inst_base_def,
       eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE, bool_to_word_def]
QED
Finalise ac_live_successful_emission
