Theory venomRunIdEquiv
Ancestors
  venomExecSemantics venomInst venomWf dretShapeDefs list option

Definition nonalloc_id_eq_def:
  nonalloc_id_eq (i:instruction) (j:instruction) <=>
    i.inst_opcode = j.inst_opcode /\
    i.inst_operands = j.inst_operands /\
    i.inst_outputs = j.inst_outputs /\
    (i.inst_opcode = ALLOCA ==> i.inst_id = j.inst_id)
End

Overload block_id_eq = ``\bb bb'.
  bb.bb_label = bb'.bb_label /\
  LIST_REL nonalloc_id_eq bb.bb_instructions bb'.bb_instructions``
Overload function_id_eq = ``\fn fn'.
  (fn with fn_blocks := []) = (fn' with fn_blocks := []) /\
  LIST_REL block_id_eq fn.fn_blocks fn'.fn_blocks``
Overload context_id_eq = ``\ctx ctx'.
  ctx.ctx_entry = ctx'.ctx_entry /\
  LIST_REL function_id_eq ctx.ctx_functions ctx'.ctx_functions``

Theorem nonalloc_id_eq_sym:
  nonalloc_id_eq i j <=> nonalloc_id_eq j i
Proof
  simp[nonalloc_id_eq_def] >> metis_tac[]
QED

val step_base_branches =
  map (fn th => (rhs (fst (dest_imp (concl (SPEC_ALL th)))), th))
    (CONJUNCTS step_inst_base_opcode_eqs);

fun simp_step_base_branch (goal as (_, tm)) =
  let
    val (_, [i,_]) = strip_comb (lhs tm)
    val (_, [_,opc,_,_,_,_]) = strip_comb i
    val branch = #2 (valOf (List.find (fn (key, _) => aconv key opc)
      step_base_branches))
  in simp[branch] goal end;

Theorem nonalloc_id_step_base:
  nonalloc_id_eq i j ==> step_inst_base i s = step_inst_base j s
Proof
  Cases_on `i` >> Cases_on `j` >>
  simp[nonalloc_id_eq_def] >> strip_tac >> gvs[] >>
  rename1 `step_inst_base (instruction _ opc _ _ _ _) _ = _` >>
  Cases_on `opc` >>
  simp_step_base_branch >>
  simp[exec_alloca_def, exec_pure1_def,
       exec_pure2_def, exec_pure3_def, exec_read0_def, exec_read1_def,
       exec_write2_def, exec_gas_def, exec_ext_call_def,
       exec_delegatecall_def, exec_create_def, parse_dret_shape_def] >> gvs[]
QED

Theorem nonalloc_id_fn_name:
  function_id_eq fn fn' ==> fn.fn_name = fn'.fn_name
Proof
  simp[] >> strip_tac >>
  qpat_assum `_ = _` (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]
QED

Theorem nonalloc_id_lookup_function:
  !fns fns' nm. LIST_REL function_id_eq fns fns' ==>
  OPTREL function_id_eq (lookup_function nm fns) (lookup_function nm fns')
Proof
  Induct >> Cases_on `fns'` >>
  simp[lookup_function_def, FIND_thm, OPTREL_def] >>
  rpt strip_tac >>
  rename1 `(if f.fn_name = nm then SOME f else _) = _` >>
  rename1 `(if f'.fn_name = nm then SOME f' else FIND _ t) = _` >>
  `f.fn_name = f'.fn_name` by metis_tac[nonalloc_id_fn_name] >>
  rw[] >> first_x_assum drule >> simp[lookup_function_def, OPTREL_def]
QED

Theorem nonalloc_id_lookup_block:
  !bbs bbs' lbl. LIST_REL block_id_eq bbs bbs' ==>
  OPTREL block_id_eq (lookup_block lbl bbs) (lookup_block lbl bbs')
Proof
  Induct >> Cases_on `bbs'` >>
  simp[lookup_block_def, FIND_thm, OPTREL_def] >> rw[] >>
  first_x_assum drule >> simp[lookup_block_def, OPTREL_def]
QED

Theorem nonalloc_id_get_instruction[local]:
  block_id_eq bb bb' ==>
  OPTREL nonalloc_id_eq (get_instruction bb k) (get_instruction bb' k)
Proof
  simp[LIST_REL_EL_EQN, get_instruction_def] >> rw[] >>
  simp[OPTREL_def]
QED

Theorem nonalloc_id_entry_label:
  function_id_eq fn fn' ==> fn_entry_label fn = fn_entry_label fn'
Proof
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED

Theorem nonalloc_id_setup_callee:
  function_id_eq fn fn' ==> setup_callee fn args s = setup_callee fn' args s
Proof
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  simp[setup_callee_def]
QED

Theorem nonalloc_id_eval_phis:
  !xs ys s. LIST_REL nonalloc_id_eq xs ys ==>
    eval_phis s xs = eval_phis s ys /\
    phi_prefix_length xs = phi_prefix_length ys
Proof
  Induct >> Cases_on `ys` >>
  simp[eval_phis_def, phi_prefix_length_def, nonalloc_id_eq_def] >>
  rw[] >> first_x_assum drule >> simp[eval_one_phi_def]
QED

Theorem nonalloc_id_run_core[local]:
  (!fuel ctx inst s ctx' inst'.
    context_id_eq ctx ctx' /\ nonalloc_id_eq inst inst' ==>
    step_inst fuel ctx inst s = step_inst fuel ctx' inst' s) /\
  (!fuel ctx bb s ctx' bb'.
    context_id_eq ctx ctx' /\ block_id_eq bb bb' ==>
    exec_block fuel ctx bb s = exec_block fuel ctx' bb' s) /\
  (!fuel ctx fn s ctx' fn'.
    context_id_eq ctx ctx' /\ function_id_eq fn fn' ==>
    run_blocks fuel ctx fn s = run_blocks fuel ctx' fn' s)
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume nonalloc_id_run_core[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [step_inst_def])) >>
  qpat_assum `nonalloc_id_eq _ _` (strip_assume_tac o REWRITE_RULE [nonalloc_id_eq_def]) >>
  Cases_on `inst'.inst_opcode = INVOKE` >> simp[nonalloc_id_step_base] >>
  `decode_invoke inst = decode_invoke inst'` by simp[decode_invoke_def] >>
  simp[] >> Cases_on `decode_invoke inst'` >> simp[] >>
  rename1 `decode_invoke inst' = SOME decoded` >> PairCases_on `decoded` >> simp[] >>
  rename1 `eval_operands ops s` >>
  rename1 `lookup_function nm ctx.ctx_functions` >>
  drule nonalloc_id_lookup_function >>
  disch_then (qspec_then `nm` mp_tac) >>
  Cases_on `lookup_function nm ctx.ctx_functions` >>
  Cases_on `lookup_function nm ctx'.ctx_functions` >> simp[OPTREL_def] >>
  strip_tac >>
  rename1 `run_blocks fuel ctx callee` >>
  rename1 `run_blocks fuel ctx' callee'` >>
  Cases_on `eval_operands ops s` >> simp[] >>
  rename1 `setup_callee callee args s` >>
  `setup_callee callee args s = setup_callee callee' args s` by
    metis_tac[nonalloc_id_setup_callee] >>
  Cases_on `setup_callee callee' args s` >> simp[] >>
  rename1 `run_blocks fuel ctx callee cs` >>
  `run_blocks fuel ctx callee cs = run_blocks fuel ctx' callee' cs` by
    (first_x_assum irule >> simp[]) >>
  simp[]
QED

Resume nonalloc_id_run_core[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  `OPTREL nonalloc_id_eq (get_instruction bb s.vs_inst_idx)
     (get_instruction bb' s.vs_inst_idx)` by metis_tac[nonalloc_id_get_instruction] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  Cases_on `get_instruction bb' s.vs_inst_idx` >> gvs[OPTREL_def] >>
  rename1 `step_inst fuel ctx i s` >>
  rename1 `step_inst fuel ctx' i' s` >>
  `step_inst fuel ctx i s = step_inst fuel ctx' i' s` by
    (first_x_assum irule >> simp[]) >>
  qpat_assum `nonalloc_id_eq _ _` (strip_assume_tac o REWRITE_RULE [nonalloc_id_eq_def]) >>
  simp[] >> Cases_on `step_inst fuel ctx' i' s` >> simp[] >>
  rw[] >> first_x_assum irule >> simp[]
QED

Resume nonalloc_id_run_core[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
  Cases_on `fuel` >> simp[] >>
  drule nonalloc_id_lookup_block >>
  disch_then (qspec_then `s.vs_current_bb` mp_tac) >>
  namedCases_on `lookup_block s.vs_current_bb fn.fn_blocks` ["", "bb"] >>
  namedCases_on `lookup_block s.vs_current_bb fn'.fn_blocks` ["", "bb'"] >>
  simp[OPTREL_def] >> strip_tac >>
  drule nonalloc_id_eval_phis >> disch_then (qspec_then `s` strip_assume_tac) >>
  namedCases_on `eval_phis s bb'.bb_instructions` ["sp", "", "", "", ""] >>
  gvs[] >>
  `exec_block n ctx bb (sp with vs_inst_idx := phi_prefix_length bb'.bb_instructions) =
   exec_block n ctx' bb' (sp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)`
    by (first_x_assum irule >> simp[]) >>
  simp[] >>
  Cases_on `exec_block n ctx' bb' (sp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)` >>
  simp[] >> rw[] >> first_x_assum irule >> simp[]
QED

Finalise nonalloc_id_run_core[local]

Theorem nonalloc_id_run_eq:
  (!fuel ctx inst s ctx' inst'.
    context_id_eq ctx ctx' /\ nonalloc_id_eq inst inst' ==>
    step_inst fuel ctx inst s = step_inst fuel ctx' inst' s) /\
  (!fuel ctx bb s ctx' bb'.
    context_id_eq ctx ctx' /\ block_id_eq bb bb' ==>
    exec_block fuel ctx bb s = exec_block fuel ctx' bb' s) /\
  (!fuel ctx fn s ctx' fn'.
    context_id_eq ctx ctx' /\ function_id_eq fn fn' ==>
    run_blocks fuel ctx fn s = run_blocks fuel ctx' fn' s) /\
  (!fuel ctx fn s ctx' fn'.
    context_id_eq ctx ctx' /\ function_id_eq fn fn' ==>
    run_function fuel ctx fn s = run_function fuel ctx' fn' s) /\
  (!fuel ctx s ctx'.
    context_id_eq ctx ctx' ==>
    run_context fuel ctx s = run_context fuel ctx' s)
Proof
  rpt conj_tac >> simp[nonalloc_id_run_core] >> rpt strip_tac
  >- (drule nonalloc_id_entry_label >> strip_tac >>
      simp[run_function_def] >> CASE_TAC >> simp[nonalloc_id_run_core]) >>
  simp[run_context_def] >> Cases_on `ctx'.ctx_entry` >> simp[] >>
  rename1 `lookup_function nm ctx.ctx_functions` >>
  drule nonalloc_id_lookup_function >>
  disch_then (qspec_then `nm` mp_tac) >>
  Cases_on `lookup_function nm ctx.ctx_functions` >>
  Cases_on `lookup_function nm ctx'.ctx_functions` >>
  simp[OPTREL_def] >> strip_tac >>
  drule nonalloc_id_entry_label >> strip_tac >>
  simp[run_function_def] >> CASE_TAC >> simp[nonalloc_id_run_core]
QED

Theorem nonalloc_id_successors[local]:
  block_id_eq bb bb' ==> bb_succs bb = bb_succs bb'
Proof
  simp[bb_succs_def] >>
  Cases_on `bb.bb_instructions` >> Cases_on `bb'.bb_instructions` >> simp[] >>
  strip_tac >>
  `nonalloc_id_eq (LAST (h::t)) (LAST (h'::t'))` by
    (gvs[LIST_REL_EL_EQN, LAST_EL] >> Cases_on `LENGTH t'` >> gvs[EL]) >>
  fs[nonalloc_id_eq_def, get_successors_def]
QED

Theorem nonalloc_id_cfg_edge[local]:
  function_id_eq f f' ==> fn_cfg_edge f a b = fn_cfg_edge f' a b
Proof
  simp[fn_cfg_edge_def, EQ_IMP_THM] >> rpt strip_tac
  >- (drule_all LIST_REL_MEM_IMP >> strip_tac >>
      fs[BETA_THM] >> metis_tac[nonalloc_id_successors]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  fs[BETA_THM] >> metis_tac[nonalloc_id_successors]
QED

Theorem nonalloc_id_fn_path[local]:
  !xs f f'. function_id_eq f f' ==> (is_fn_path f xs <=> is_fn_path f' xs)
Proof
  Induct >> simp[is_fn_path_def] >> Cases_on `xs` >>
  simp[is_fn_path_def] >> metis_tac[nonalloc_id_cfg_edge]
QED

Theorem nonalloc_id_block_output[local]:
  LIST_REL block_id_eq bbs bbs' /\ MEM b' bbs' /\
  MEM i' b'.bb_instructions /\ MEM v i'.inst_outputs ==>
  ?b i. MEM b bbs /\ b.bb_label = b'.bb_label /\
         MEM i b.bb_instructions /\ MEM v i.inst_outputs
Proof
  strip_tac >> drule_all LIST_REL_MEM_IMP_R >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  fs[BETA_THM] >>
  `?i. MEM i b.bb_instructions /\ nonalloc_id_eq i i'` by
    metis_tac[LIST_REL_MEM_IMP_R] >>
  fs[nonalloc_id_eq_def] >> metis_tac[]
QED

Theorem nonalloc_id_def_at_block_end[local]:
  function_id_eq supplied raw /\ block_id_eq bb raw_bb /\
  def_on_all_paths raw raw_bb NONE v ==>
  def_on_all_paths supplied bb NONE v
Proof
  strip_tac >>
  `fn_entry_label supplied = fn_entry_label raw` by metis_tac[nonalloc_id_entry_label] >>
  qpat_x_assum `def_on_all_paths raw _ _ _` mp_tac >>
  simp[def_on_all_paths_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `path` mp_tac) >>
  impl_tac >- metis_tac[nonalloc_id_fn_path] >>
  strip_tac
  >- (disj1_tac >> qexists_tac `k` >> simp[] >>
      drule_all nonalloc_id_block_output >> metis_tac[]) >>
  disj2_tac >> qexists_tac `i` >>
  fs[LIST_REL_EL_EQN] >>
  `nonalloc_id_eq (EL i bb.bb_instructions) (EL i raw_bb.bb_instructions)` by
    metis_tac[] >>
  fs[nonalloc_id_eq_def]
QED

Theorem nonalloc_id_defs_reach_uses:
  function_id_eq supplied raw /\
  EVERY (\bb. ALL_DISTINCT bb.bb_instructions) raw.fn_blocks /\
  fn_defs_reach_uses raw ==>
  fn_defs_reach_uses supplied
Proof
  strip_tac >>
  simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP >>
  disch_then (qx_choose_then `raw_bb` strip_assume_tac) >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    metis_tac[MEM_EL] >>
  `k < LENGTH raw_bb.bb_instructions` by metis_tac[LIST_REL_LENGTH] >>
  qabbrev_tac `raw_inst = EL k raw_bb.bb_instructions` >>
  `MEM raw_inst raw_bb.bb_instructions /\ nonalloc_id_eq inst raw_inst` by
    (fs[Abbr `raw_inst`, LIST_REL_EL_EQN] >> metis_tac[EL_MEM]) >>
  `inst.inst_opcode = raw_inst.inst_opcode /\ inst.inst_operands = raw_inst.inst_operands` by
    fs[nonalloc_id_eq_def] >>
  qpat_assum `fn_defs_reach_uses raw`
    (qspecl_then [`raw_bb`, `raw_inst`] mp_tac o REWRITE_RULE[fn_defs_reach_uses_def]) >>
  Cases_on `raw_inst.inst_opcode = PHI` >> simp[] >> strip_tac
  >- suspend "phi" >>
  suspend "ordinary"
QED

Resume nonalloc_id_defs_reach_uses[phi]:
  rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP >>
  disch_then (qx_choose_then `raw_pred` strip_assume_tac) >>
  irule nonalloc_id_def_at_block_end >>
  qexistsl_tac [`raw`, `raw_pred`] >> simp[] >>
  metis_tac[nonalloc_id_cfg_edge]
QED

Resume nonalloc_id_defs_reach_uses[ordinary]:
  rpt gen_tac >> strip_tac >>
  `def_on_all_paths raw raw_bb (SOME raw_inst) v` by metis_tac[] >>
  `fn_entry_label supplied = fn_entry_label raw` by metis_tac[nonalloc_id_entry_label] >>
  `ALL_DISTINCT raw_bb.bb_instructions` by fs[EVERY_MEM] >>
  fs[BETA_THM] >>
  qpat_x_assum `def_on_all_paths raw _ _ _` mp_tac >>
  REWRITE_TAC[def_on_all_paths_def, optionTheory.option_case_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `path` mp_tac) >>
  impl_tac >- metis_tac[nonalloc_id_fn_path] >>
  strip_tac
  >- (disj1_tac >>
      qpat_assum `m < LENGTH path - 1` (exists_tac o rand o rator o concl) >>
      asm_rewrite_tac[] >> drule_all nonalloc_id_block_output >> metis_tac[]) >>
  disj2_tac >>
  `i < k` by (fs[Abbr `raw_inst`] >> metis_tac[ALL_DISTINCT_EL_IMP]) >>
  qexists_tac `i` >>
  `nonalloc_id_eq (EL i bb.bb_instructions) (EL i raw_bb.bb_instructions)` by
    (fs[LIST_REL_EL_EQN] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  fs[nonalloc_id_eq_def] >> qexists_tac `k` >> simp[]
QED

Finalise nonalloc_id_defs_reach_uses
