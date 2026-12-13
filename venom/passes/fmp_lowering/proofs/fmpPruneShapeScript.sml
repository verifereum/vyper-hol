Theory fmpPruneShape
Ancestors
  o2UnitShapeDefs o2UnitShapeProps o2PassContract
  fmpPruneDefs fmpLowerDefs fmpWfDefs callLayoutDefs dfgAnalysisProps
  venomInst venomWf o1PassContract contextCodegenRel rich_list
  list pred_set arithmetic lowerDloadRevertSuffix[qualified]
  simplifyCfgStruct[qualified] removeUnusedStructProofs[qualified]
  fmpStepList[qualified] venomInstIdsProps[qualified]
  makeSsaCurrentWfSsa[qualified]

Theorem fmp_prune_chain_insts_mem:
  MEM inst (fmp_prune_chain_insts (dfg_build_function fn) vars) <=>
  MEM inst (fn_insts fn) /\
  ?v. MEM v vars /\ MEM (Var v) inst.inst_operands
Proof
  simp[fmp_prune_chain_insts_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[dfg_build_function_uses_sound,
            dfg_build_function_uses_complete, MEM_operand_vars_eq_Var]
QED

Triviality chain_step_mem:
  MEM w (fmp_prune_chain_step (dfg_build_function fn) vars) <=>
  MEM w vars \/
  ?inst v. MEM inst (fn_insts fn) /\ MEM v vars /\
           MEM (Var v) inst.inst_operands /\ MEM w inst.inst_outputs
Proof
  simp[fmp_prune_chain_step_def, MEM_nub, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       fmp_prune_chain_insts_mem] >>
  metis_tac[]
QED

Triviality chain_step_subset:
  set vars SUBSET set (fmp_prune_chain_step (dfg_build_function fn) vars) /\
  set (fmp_prune_chain_step (dfg_build_function fn) vars) SUBSET
    (set vars UNION set (fn_defined_values fn))
Proof
  simp[SUBSET_DEF, chain_step_mem, fn_defined_values_def, inst_defs_def,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality chain_step_cong:
  set xs = set ys ==>
  set (fmp_prune_chain_step (dfg_build_function fn) xs) =
  set (fmp_prune_chain_step (dfg_build_function fn) ys)
Proof
  rw[EXTENSION, chain_step_mem]
QED

Triviality chain_funpow_stable:
  set (fmp_prune_chain_step (dfg_build_function fn) vars) = set vars ==>
  set (FUNPOW (fmp_prune_chain_step (dfg_build_function fn)) n vars) =
  set vars
Proof
  Induct_on ‘n’ >> simp[FUNPOW_SUC] >>
  metis_tac[chain_step_cong]
QED

Triviality chain_missing_decreases:
  set (fmp_prune_chain_step (dfg_build_function fn) vars) <> set vars ==>
  CARD (set (fn_defined_values fn) DIFF
        set (fmp_prune_chain_step (dfg_build_function fn) vars)) <
  CARD (set (fn_defined_values fn) DIFF set vars)
Proof
  strip_tac >>
  irule CARD_PSUBSET >>
  simp[PSUBSET_DEF] >>
  mp_tac (Q.INST [‘vars’ |-> ‘vars’, ‘fn’ |-> ‘fn’] chain_step_subset) >>
  fs[SUBSET_DEF, EXTENSION] >>
  metis_tac[]
QED

Triviality chain_funpow_closed:
  !n vars.
    CARD (set (fn_defined_values fn) DIFF set vars) <= n ==>
    set (fmp_prune_chain_step (dfg_build_function fn)
           (FUNPOW (fmp_prune_chain_step (dfg_build_function fn)) n vars)) =
    set (FUNPOW (fmp_prune_chain_step (dfg_build_function fn)) n vars)
Proof
  Induct
  >- (PURE_REWRITE_TAC[FUNPOW_0, LESS_EQ_0] >>
      rpt strip_tac >> CCONTR_TAC >>
      drule chain_missing_decreases >> strip_tac >> decide_tac) >>
  rpt strip_tac >>
  Cases_on ‘set (fmp_prune_chain_step (dfg_build_function fn) vars) = set vars’
  >- metis_tac[chain_funpow_stable, chain_step_cong] >>
  drule chain_missing_decreases >> strip_tac >>
  ONCE_REWRITE_TAC[FUNPOW] >>
  first_x_assum irule >> decide_tac
QED

Theorem fmp_prune_chain_vars_closed:
  set (fmp_prune_chain_step (dfg_build_function fn)
         (fmp_prune_chain_vars fn root)) =
  set (fmp_prune_chain_vars fn root)
Proof
  simp[fmp_prune_chain_vars_def] >>
  irule chain_funpow_closed >>
  irule LESS_EQ_TRANS >>
  qexists_tac ‘CARD (set (fn_defined_values fn))’ >>
  simp[CARD_LIST_TO_SET, CARD_SUBSET, DIFF_SUBSET]
QED

Theorem fmp_prune_chain_vars_root:
  MEM root (fmp_prune_chain_vars fn root)
Proof
  simp[fmp_prune_chain_vars_def] >>
  qspec_tac (‘LENGTH (fn_defined_values fn)’, ‘n’) >>
  Induct >> simp[FUNPOW_SUC, chain_step_mem]
QED

Theorem fmp_prune_dead_outputs:
  fmp_prune_dead_chain fn root = SOME removed ==>
  EVERY (\inst. inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI) removed /\
  (!inst w. MEM inst removed /\ MEM w inst.inst_outputs ==>
            MEM w (fmp_prune_chain_vars fn root)) /\
  (!inst w. MEM inst (fn_insts fn) /\ ~MEM inst removed /\
            MEM (Var w) inst.inst_operands ==>
            ~MEM w (fmp_prune_chain_vars fn root))
Proof
  rw[fmp_prune_dead_chain_def, AllCaseEqs()] >>
  gvs[fmp_prune_chain_insts_mem] >>
  mp_tac (Q.INST [‘fn’ |-> ‘fn’, ‘root’ |-> ‘root’]
                 fmp_prune_chain_vars_closed) >>
  simp[EXTENSION, chain_step_mem] >>
  metis_tac[]
QED

Definition fmp_prune_keep_def:
  fmp_prune_keep first param removed =
    (\i. (first ==> i <> param) /\ ~MEM i removed)
End

Definition fmp_prune_kept_inst_def:
  fmp_prune_kept_inst first n =
    (\i. if first /\ i.inst_opcode = RETPC_PARAM then set_param_index n i else i)
End

Theorem fmp_prune_kept_inst_fields[simp]:
  (fmp_prune_kept_inst first n i).inst_opcode = i.inst_opcode /\
  (fmp_prune_kept_inst first n i).inst_id = i.inst_id /\
  (fmp_prune_kept_inst first n i).inst_outputs = i.inst_outputs /\
  ((fmp_prune_kept_inst first n i).inst_opcode <> RETPC_PARAM ==>
   fmp_prune_kept_inst first n i = i) /\
  (inst_wf i ==>
   (MEM (Var v) (fmp_prune_kept_inst first n i).inst_operands <=>
    MEM (Var v) i.inst_operands))
Proof
  rw[fmp_prune_kept_inst_def, set_param_index_def] >>
  fs[inst_wf_def]
QED

Definition fmp_prune_kept_block_def:
  fmp_prune_kept_block first n param removed =
    (\bb. bb with bb_instructions :=
      MAP (fmp_prune_kept_inst first n)
        (FILTER (fmp_prune_keep first param removed) bb.bb_instructions))
End

Theorem fmp_prune_delete_blocks:
  (fmp_prune_delete fn param removed).fn_blocks =
    case fn.fn_blocks of
      [] => []
    | entry::rest =>
        fmp_prune_kept_block T (LENGTH (fn_user_param_insts fn))
          param removed entry ::
        MAP (fmp_prune_kept_block F (LENGTH (fn_user_param_insts fn))
               param removed) rest
Proof
  Cases_on ‘fn.fn_blocks’ >>
  simp[fmp_prune_delete_def, fmp_prune_kept_block_def,
       fmp_prune_kept_inst_def, fmp_prune_keep_def,
       rich_listTheory.FILTER_FILTER]
QED

Theorem fmp_prune_function_cases:
  fmp_prune_function fn = SOME fn' ==>
  fn' = fn \/
  ?param root removed.
    fn_hidden_fmp_param fn = SOME param /\
    param.inst_opcode = FMP_PARAM /\
    param.inst_outputs = [root] /\
    fmp_prune_dead_chain fn root = SOME removed /\
    fn' = (fmp_prune_delete fn param removed) with fn_fmp_signature :=
      SOME <| fms_has_fmp_param := F; fms_publishes := F |>
Proof
  rw[fmp_prune_function_def, AllCaseEqs()] >>
  fs[fn_hidden_fmp_param_def] >>
  imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >>
  metis_tac[]
QED

Theorem fmp_prune_terminator_kept:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\inst. inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI) removed /\
  is_terminator i.inst_opcode ==>
  fmp_prune_keep first param removed i /\
  fmp_prune_kept_inst first n i = i
Proof
  ‘~is_terminator ASSIGN /\ ~is_terminator PHI /\
   ~is_terminator FMP_PARAM /\ ~is_terminator RETPC_PARAM’ by EVAL_TAC >>
  rw[fmp_prune_keep_def, fmp_prune_kept_inst_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality fmp_prune_kept_block_split:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\inst. inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI) removed /\
  bb_well_formed bb ==>
  (fmp_prune_kept_block first n param removed bb).bb_instructions =
    MAP (fmp_prune_kept_inst first n)
        (FILTER (fmp_prune_keep first param removed) (FRONT bb.bb_instructions)) ++
    [LAST bb.bb_instructions]
Proof
  strip_tac >> fs[bb_well_formed_def] >>
  drule_all_then strip_assume_tac fmp_prune_terminator_kept >>
  `bb.bb_instructions = FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]` by
    simp[APPEND_FRONT_LAST] >>
  simp[fmp_prune_kept_block_def] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[FILTER_APPEND_DISTRIB]
QED

Triviality kept_block_last:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\inst. inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI) removed /\
  bb_well_formed bb ==>
  (fmp_prune_kept_block first n param removed bb).bb_instructions <> [] /\
  LAST (fmp_prune_kept_block first n param removed bb).bb_instructions =
      LAST bb.bb_instructions
Proof
  strip_tac >> drule_all_then (fn th => simp[th, LAST_APPEND_NOT_NIL])
    fmp_prune_kept_block_split
QED

Theorem fmp_prune_kept_block_succs[simp]:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\inst. inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI) removed /\
  bb_well_formed bb ==>
  bb_succs (fmp_prune_kept_block first n param removed bb) = bb_succs bb
Proof
  strip_tac >>
  drule_all_then (qspecl_then [‘n’, ‘first’] strip_assume_tac)
    kept_block_last >>
  fs[bb_well_formed_def] >>
  Cases_on ‘bb.bb_instructions’ >>
  Cases_on ‘(fmp_prune_kept_block first n param removed bb).bb_instructions’ >>
  gvs[bb_succs_def]
QED


Definition fmp_prune_index_def:
  fmp_prune_index first param removed insts i =
    LENGTH (FILTER (fmp_prune_keep first param removed) (TAKE i insts))
End

(* Backward scans may cross a deleted instruction only with operands
   outside the dead chain. A surviving copy cannot lead into the chain. *)
Definition fmp_prune_rfp_safe_def:
  fmp_prune_rfp_safe vs op <=> !v. op = Var v ==> ~MEM v vs
End

Definition fmp_prune_rfp_scan_ok_def:
  fmp_prune_rfp_scan_ok keep vs i <=>
    if keep i then EVERY (fmp_prune_rfp_safe vs) i.inst_operands
    else EVERY (\v. MEM v vs) i.inst_outputs
End

Triviality fmp_prune_rfp_resolve_cons:
  resolve_block_assigns (i::xs) op =
  case step_back_assign i op of
    NONE => op
  | SOME src => resolve_block_assigns xs src
Proof
  Cases_on `op` >> simp[resolve_block_assigns_def, step_back_assign_def] >>
  rw[resolve_block_assigns_def]
QED

Triviality fmp_prune_rfp_step_kept:
  step_back_assign (fmp_prune_kept_inst first n i) op = step_back_assign i op
Proof
  Cases_on `i.inst_opcode = RETPC_PARAM` >>
  simp[fmp_prune_kept_inst_fields] >>
  Cases_on `op` >> simp[step_back_assign_def]
QED

Triviality fmp_prune_rfp_step_safe:
  EVERY (fmp_prune_rfp_safe vs) i.inst_operands /\
  fmp_prune_rfp_safe vs op /\ step_back_assign i op = SOME src ==>
  fmp_prune_rfp_safe vs src
Proof
  rw[fmp_prune_rfp_safe_def, EVERY_MEM] >>
  mp_tac (Q.INST [`P` |-> `COMPL (set vs)`, `inst` |-> `i`, `op'` |-> `Var v`]
    contextCodegenRelPropsTheory.step_back_assign_preserves_vars) >>
  simp[] >> metis_tac[]
QED

Triviality fmp_prune_rfp_step_dropped:
  EVERY (\v. MEM v vs) i.inst_outputs /\ fmp_prune_rfp_safe vs op ==>
  step_back_assign i op = SOME op
Proof
  strip_tac >> irule contextCodegenRelPropsTheory.step_back_assign_no_write >>
  Cases_on `op` >> fs[fmp_prune_rfp_safe_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_prune_rfp_resolve[local]:
  !xs op.
    EVERY (fmp_prune_rfp_scan_ok keep vs) xs /\ fmp_prune_rfp_safe vs op ==>
    fmp_prune_rfp_safe vs (resolve_block_assigns xs op) /\
    resolve_block_assigns (MAP (fmp_prune_kept_inst first n) (FILTER keep xs)) op =
      resolve_block_assigns xs op
Proof
  Induct >- simp[resolve_block_assigns_def] >>
  rpt gen_tac >> simp[fmp_prune_rfp_scan_ok_def] >>
  Cases_on `keep h` >> simp[fmp_prune_rfp_resolve_cons, fmp_prune_rfp_step_kept] >>
  strip_tac
  >- (Cases_on `step_back_assign h op` >- simp[] >>
      drule_all_then assume_tac fmp_prune_rfp_step_safe >> simp[]) >>
  drule_all_then (fn th => simp[th]) fmp_prune_rfp_step_dropped
QED

Theorem fmp_prune_rfp_same[local]:
  !xs op1 op2.
    EVERY (fmp_prune_rfp_scan_ok keep vs) xs /\
    fmp_prune_rfp_safe vs op1 /\ fmp_prune_rfp_safe vs op2 ==>
    (same_after_assigns (MAP (fmp_prune_kept_inst first n) (FILTER keep xs)) op1 op2
     <=> same_after_assigns xs op1 op2)
Proof
  Induct >> simp[same_after_assigns_def] >> rpt gen_tac >>
  simp[fmp_prune_rfp_scan_ok_def] >>
  Cases_on `keep h` >> simp[same_after_assigns_def, fmp_prune_rfp_step_kept] >>
  strip_tac
  >- (Cases_on `op1 = op2` >> simp[] >>
      Cases_on `step_back_assign h op1` >> simp[] >>
      Cases_on `step_back_assign h op2` >> simp[] >>
      metis_tac[fmp_prune_rfp_step_safe]) >>
  `step_back_assign h op1 = SOME op1 /\ step_back_assign h op2 = SOME op2` by
    metis_tac[fmp_prune_rfp_step_dropped] >>
  Cases_on `op1 = op2` >> simp[contextCodegenRelPropsTheory.same_after_assigns_refl]
QED

Theorem fmp_prune_keep_output:
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] /\
  MEM v inst.inst_outputs /\ ~MEM v (fmp_prune_chain_vars fn root) ==>
  fmp_prune_keep first param removed inst
Proof
  strip_tac >> drule_then strip_assume_tac fmp_prune_dead_outputs >>
  `inst <> param` by (strip_tac >> gvs[fmp_prune_chain_vars_root]) >>
  simp[fmp_prune_keep_def] >> metis_tac[]
QED

Theorem fmp_prune_kept_read_outside_chain:
  fmp_prune_dead_chain fn root = SOME removed /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  fmp_prune_keep first param removed i /\ MEM (Var v) i.inst_operands ==>
  ~MEM v (fmp_prune_chain_vars fn root)
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_then strip_assume_tac fmp_prune_dead_outputs >>
  fs[fmp_prune_keep_def] >> metis_tac[]
QED

Triviality fmp_prune_rfp_scan_ok_block:
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] /\
  MEM bb fn.fn_blocks ==>
  EVERY (fmp_prune_rfp_scan_ok (fmp_prune_keep first param removed)
           (fmp_prune_chain_vars fn root)) bb.bb_instructions
Proof
  strip_tac >> simp[EVERY_MEM, fmp_prune_rfp_scan_ok_def] >>
  qx_gen_tac `i` >> strip_tac >> IF_CASES_TAC >>
  simp[EVERY_MEM, fmp_prune_rfp_safe_def] >>
  metis_tac[fmp_prune_kept_read_outside_chain, fmp_prune_keep_output]
QED

Triviality fmp_prune_rfp_split_indices:
  i < j /\ j < LENGTH xs ==>
  ?pre mid post.
    xs = pre ++ EL i xs :: mid ++ EL j xs :: post /\
    i = LENGTH pre /\ j = LENGTH pre + SUC (LENGTH mid)
Proof
  strip_tac >>
  qexistsl_tac [`TAKE i xs`, `TAKE (j - SUC i) (DROP (SUC i) xs)`,
                `DROP (SUC j) xs`] >>
  `i < LENGTH xs /\ j - SUC i + SUC i = j` by decide_tac >>
  `j - SUC i <= LENGTH (DROP (SUC i) xs)` by (simp[LENGTH_DROP] >> decide_tac) >>
  simp[LENGTH_TAKE] >>
  `DROP (j - SUC i) (DROP (SUC i) xs) = EL j xs :: DROP (SUC j) xs` by
    simp[DROP_DROP, DROP_CONS_EL] >>
  `DROP (SUC i) xs =
   TAKE (j - SUC i) (DROP (SUC i) xs) ++ EL j xs :: DROP (SUC j) xs` by
    metis_tac[TAKE_DROP] >>
  `xs = TAKE i xs ++ EL i xs :: DROP (SUC i) xs` by
    metis_tac[TAKE_DROP, DROP_CONS_EL] >>
  pop_assum (fn th => GEN_REWRITE_TAC LAND_CONV empty_rewrites [th]) >>
  fs[APPEND_ASSOC]
QED

Theorem fmp_prune_rfp_filter_segment[local]:
  xs = pre ++ a::mid ++ b::post /\
  fmp_prune_keep first param removed a /\ fmp_prune_keep first param removed b ==>
  MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) xs) =
    MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) pre) ++
    fmp_prune_kept_inst first n a ::
    MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) mid) ++
    fmp_prune_kept_inst first n b ::
    MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) post) /\
  fmp_prune_index first param removed xs (LENGTH pre) =
    LENGTH (MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) pre)) /\
  fmp_prune_index first param removed xs (LENGTH pre + SUC (LENGTH mid)) =
    LENGTH (MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) pre)) +
    SUC (LENGTH (MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) mid)))
Proof
  strip_tac >> qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  simp[fmp_prune_index_def, FILTER_APPEND_DISTRIB, MAP_APPEND,
       rich_listTheory.TAKE_APPEND, TAKE_LENGTH_TOO_LONG,
       DECIDE ``(p + SUC m) - p = SUC m``, DECIDE ``p - (p + SUC m) = 0``]
QED

Triviality fmp_prune_rfp_gap:
  bb.bb_instructions = pre ++ a::mid ++ b::post /\
  pseudos_prefix bb /\ a.inst_opcode = RETURNDATACOPY /\
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed ==>
  (EVERY (\i. i.inst_opcode = ASSIGN)
      (MAP (fmp_prune_kept_inst first n) (FILTER (fmp_prune_keep first param removed) mid))
   <=> EVERY (\i. i.inst_opcode = ASSIGN) mid)
Proof
  strip_tac >> simp[EVERY_MAP, EVERY_MEM, MEM_FILTER] >> eq_tac
  >- (strip_tac >> qx_gen_tac `i` >> strip_tac >>
      `~is_pseudo i.inst_opcode` by
        (CCONTR_TAC >> fs[MEM_EL] >> rename1 `i = EL k mid` >>
         qpat_x_assum `pseudos_prefix bb` (mp_tac o REWRITE_RULE [pseudos_prefix_def]) >>
         disch_then (qspecl_then [`LENGTH pre`, `LENGTH pre + SUC k`] mp_tac) >>
         gvs[EL_APPEND, is_pseudo_def, DECIDE ``(p + SUC m) - p = SUC m``]) >>
      fs[fmp_prune_keep_def, EVERY_MEM] >> metis_tac[is_pseudo_def]) >>
  metis_tac[]
QED

Triviality fmp_prune_rfp_queries:
  EVERY (fmp_prune_rfp_scan_ok keep vs) (pre ++ mid) /\
  EVERY (fmp_prune_rfp_safe vs) [p;src;rds;p';rds'] ==>
  (same_after_assigns (REVERSE (MAP (fmp_prune_kept_inst first n) (FILTER keep pre)))
      src (Lit 0w) /\
   same_after_assigns (REVERSE (MAP (fmp_prune_kept_inst first n) (FILTER keep pre))) p
     (resolve_block_assigns (REVERSE (MAP (fmp_prune_kept_inst first n) (FILTER keep mid))) p') /\
   same_after_assigns (REVERSE (MAP (fmp_prune_kept_inst first n) (FILTER keep pre))) rds
     (resolve_block_assigns (REVERSE (MAP (fmp_prune_kept_inst first n) (FILTER keep mid))) rds') <=>
   same_after_assigns (REVERSE pre) src (Lit 0w) /\
   same_after_assigns (REVERSE pre) p (resolve_block_assigns (REVERSE mid) p') /\
   same_after_assigns (REVERSE pre) rds (resolve_block_assigns (REVERSE mid) rds'))
Proof
  simp[GSYM MAP_REVERSE, GSYM FILTER_REVERSE, EVERY_APPEND] >> strip_tac >>
  `!op. fmp_prune_rfp_safe vs op ==>
     fmp_prune_rfp_safe vs (resolve_block_assigns (REVERSE mid) op) /\
     resolve_block_assigns (MAP (fmp_prune_kept_inst first n) (FILTER keep (REVERSE mid))) op =
       resolve_block_assigns (REVERSE mid) op` by
    (gen_tac >> strip_tac >> irule fmp_prune_rfp_resolve >> simp[]) >>
  `!x y. fmp_prune_rfp_safe vs x /\ fmp_prune_rfp_safe vs y ==>
     (same_after_assigns (MAP (fmp_prune_kept_inst first n) (FILTER keep (REVERSE pre))) x y
      <=> same_after_assigns (REVERSE pre) x y)` by
    (rpt strip_tac >> irule fmp_prune_rfp_same >> qexists_tac `vs` >> simp[]) >>
  simp[fmp_prune_rfp_safe_def]
QED

Triviality fmp_prune_rfp_transport_segment:
  fmp_prune_dead_chain fn root = SOME removed /\
  param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
  MEM bb fn.fn_blocks /\ pseudos_prefix bb /\
  bb.bb_instructions = pre ++ a::mid ++ b::post /\
  fmp_prune_keep first param removed a /\ fmp_prune_keep first param removed b ==>
  (revert_forward_pair (fmp_prune_kept_block first n param removed bb)
      (fmp_prune_index first param removed bb.bb_instructions (LENGTH pre))
      (fmp_prune_index first param removed bb.bb_instructions (LENGTH pre + SUC (LENGTH mid)))
   <=> revert_forward_pair bb (LENGTH pre) (LENGTH pre + SUC (LENGTH mid)))
Proof
  strip_tac >>
  drule_all_then (qspec_then `n` strip_assume_tac) fmp_prune_rfp_filter_segment >>
  drule_all_then (qspec_then `first` assume_tac) fmp_prune_rfp_scan_ok_block >>
  qabbrev_tac `keep = fmp_prune_keep first param removed` >>
  qabbrev_tac `pre' = MAP (fmp_prune_kept_inst first n) (FILTER keep pre)` >>
  qabbrev_tac `mid' = MAP (fmp_prune_kept_inst first n) (FILTER keep mid)` >>
  `(fmp_prune_kept_block first n param removed bb).bb_instructions =
   pre' ++ fmp_prune_kept_inst first n a :: mid' ++ fmp_prune_kept_inst first n b ::
            MAP (fmp_prune_kept_inst first n) (FILTER keep post)` by
    simp[fmp_prune_kept_block_def, Abbr `keep`] >>
  (let
     val normal = PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]
     val segment_iff = normal lowerDloadRevertSuffixTheory.ld_revert_pair_segment_iff
     val add_segment = assume_tac o MATCH_MP segment_iff o normal
   in
     pop_assum add_segment >> qpat_assum `bb.bb_instructions = _` add_segment
   end) >>
  asm_rewrite_tac[] >>
  Cases_on `a.inst_opcode = RETURNDATACOPY` >> simp[] >>
  Cases_on `b.inst_opcode = REVERT` >> simp[] >>
  `fmp_prune_kept_inst first n a = a /\ fmp_prune_kept_inst first n b = b` by
    simp[fmp_prune_kept_inst_def] >>
  drule_then strip_assume_tac fmp_prune_dead_outputs >>
  `EVERY (\i. i.inst_opcode = ASSIGN) mid' <=> EVERY (\i. i.inst_opcode = ASSIGN) mid` by
    (simp[Abbr `mid'`, Abbr `keep`] >> irule fmp_prune_rfp_gap >> metis_tac[]) >>
  simp[] >>
  qpat_x_assum `EVERY (fmp_prune_rfp_scan_ok _ _) bb.bb_instructions` mp_tac >>
  simp[EVERY_APPEND, fmp_prune_rfp_scan_ok_def] >>
  strip_tac >>
  `!p src rds p' rds'.
     a.inst_operands = [p;src;rds] /\ b.inst_operands = [p';rds'] ==>
     (same_after_assigns (REVERSE pre') src (Lit 0w) /\
      same_after_assigns (REVERSE pre') p (resolve_block_assigns (REVERSE mid') p') /\
      same_after_assigns (REVERSE pre') rds (resolve_block_assigns (REVERSE mid') rds') <=>
      same_after_assigns (REVERSE pre) src (Lit 0w) /\
      same_after_assigns (REVERSE pre) p (resolve_block_assigns (REVERSE mid) p') /\
      same_after_assigns (REVERSE pre) rds (resolve_block_assigns (REVERSE mid) rds'))`
    suffices_by (POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> simp[Abbr `pre'`, Abbr `mid'`] >>
  irule fmp_prune_rfp_queries >>
  qexists_tac `fmp_prune_chain_vars fn root` >>
  fs[EVERY_APPEND]
QED

Triviality fmp_prune_index_mono:
  !xs i j. i <= j ==>
    fmp_prune_index first param removed xs i <= fmp_prune_index first param removed xs j
Proof
  Induct >> simp[fmp_prune_index_def] >>
  rpt gen_tac >> Cases_on `i` >> simp[] >>
  Cases_on `j` >> simp[] >>
  Cases_on `fmp_prune_keep first param removed h` >> fs[fmp_prune_index_def]
QED

Theorem fmp_prune_rfp_index:
  fmp_prune_dead_chain fn root = SOME removed /\
  param.inst_opcode = FMP_PARAM /\ param.inst_outputs = [root] /\
  MEM bb fn.fn_blocks /\ bb_well_formed bb /\ pseudos_prefix bb /\
  i < LENGTH bb.bb_instructions /\ j < LENGTH bb.bb_instructions /\
  fmp_prune_keep first param removed (EL i bb.bb_instructions) /\
  fmp_prune_keep first param removed (EL j bb.bb_instructions) ==>
  (revert_forward_pair (fmp_prune_kept_block first n param removed bb)
     (fmp_prune_index first param removed bb.bb_instructions i)
     (fmp_prune_index first param removed bb.bb_instructions j) <=>
   revert_forward_pair bb i j)
Proof
  strip_tac >> Cases_on `i < j`
  >- (drule_all_then strip_assume_tac fmp_prune_rfp_split_indices >>
      qpat_x_assum `i = LENGTH _` SUBST_ALL_TAC >>
      qpat_x_assum `j = LENGTH _ + SUC (LENGTH _)` SUBST_ALL_TAC >>
      irule fmp_prune_rfp_transport_segment >> metis_tac[]) >>
  `fmp_prune_index first param removed bb.bb_instructions j <=
   fmp_prune_index first param removed bb.bb_instructions i` by
    (irule fmp_prune_index_mono >> decide_tac) >>
  simp[revert_forward_pair_def] >> decide_tac
QED


(* ===== Block geometry and CFG ===== *)

Triviality fmp_prune_kept_block_prefix_indexed:
  (!i j. i < j /\ j < LENGTH bb.bb_instructions /\
         P ((EL j bb.bb_instructions).inst_opcode) ==>
         P ((EL i bb.bb_instructions).inst_opcode)) ==>
  !i j. i < j /\
        j < LENGTH (fmp_prune_kept_block first n param removed bb).bb_instructions /\
        P ((EL j (fmp_prune_kept_block first n param removed bb).bb_instructions).inst_opcode) ==>
        P ((EL i (fmp_prune_kept_block first n param removed bb).bb_instructions).inst_opcode)
Proof
  simp[fmp_prune_kept_block_def] >> rpt strip_tac >>
  drule_all_then (qx_choosel_then [`u`, `v`] strip_assume_tac)
    removeUnusedStructProofsTheory.filter_el_mono >>
  `i < LENGTH (FILTER (fmp_prune_keep first param removed) bb.bb_instructions)` by
    decide_tac >>
  `P ((EL v bb.bb_instructions).inst_opcode)` by
    (qpat_x_assum `P ((EL j _).inst_opcode)` mp_tac >> simp[EL_MAP]) >>
  simp[EL_MAP] >> first_x_assum irule >> qexists_tac `v` >> simp[]
QED

Triviality fmp_prune_kept_block_terminal:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  bb_well_formed bb ==>
  fmpStepList$list_terminal (\i. is_terminator i.inst_opcode)
    (fmp_prune_kept_block first n param removed bb).bb_instructions
Proof
  strip_tac >>
  drule_then assume_tac simplifyCfgStructTheory.bb_well_formed_front_nonterminators >>
  drule_all_then (fn th => PURE_ONCE_REWRITE_TAC [th]) fmp_prune_kept_block_split >>
  fs[bb_well_formed_def] >>
  simp[fmpStepListTheory.list_terminal_append,
       fmpStepListTheory.list_terminal_def, EVERY_MAP, EVERY_MEM, MEM_FILTER] >>
  qpat_x_assum `EVERY _ (FRONT _)` mp_tac >> simp[EVERY_MEM]
QED

Theorem fmp_prune_kept_block_wf_prefix:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  bb_well_formed bb ==>
  bb_well_formed (fmp_prune_kept_block first n param removed bb) /\
  (pseudos_prefix bb ==>
   pseudos_prefix (fmp_prune_kept_block first n param removed bb))
Proof
  strip_tac >> conj_tac
  >- (simp[fmpStepChunkTheory.bb_well_formed_list] >> conj_tac
      >- (irule fmp_prune_kept_block_terminal >> simp[]) >>
      simp[fmpStepListTheory.list_prefix_indexed] >>
      mp_tac (Q.INST [`P` |-> `\op. op = PHI`] fmp_prune_kept_block_prefix_indexed) >>
      fs[bb_well_formed_def] >> (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  simp[pseudos_prefix_def] >>
  mp_tac (Q.INST [`P` |-> `is_pseudo`] fmp_prune_kept_block_prefix_indexed) >>
  simp[]
QED

Triviality fmp_prune_kept_block_projection_sublist:
  (!i. project (fmp_prune_kept_inst first n i) = project i) ==>
  sublist
    (FLAT (MAP project (fmp_prune_kept_block first n param removed bb).bb_instructions))
    (FLAT (MAP project bb.bb_instructions))
Proof
  strip_tac >>
  simp[fmp_prune_kept_block_def, MAP_MAP_o, combinTheory.o_DEF, ETA_THM,
       simplifyCfgStructTheory.sublist_flat_map_filter]
QED

Theorem fmp_prune_delete_projection_sublist:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  (!i first. project (fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i) =
             project i) ==>
  sublist (FLAT (MAP project (fn_insts fn'))) (FLAT (MAP project (fn_insts fn)))
Proof
  strip_tac >>
  simp[fn_insts_def, fmp_prune_delete_blocks,
       simplifyCfgStructTheory.fn_insts_projection_blocks] >>
  qpat_x_assum `fn'.fn_blocks = _` kall_tac >>
  qabbrev_tac `n = LENGTH (fn_user_param_insts fn)` >>
  Cases_on `fn.fn_blocks` >> simp[sublist_refl] >>
  irule sublist_append_pair >> conj_tac
  >- (irule fmp_prune_kept_block_projection_sublist >> simp[]) >>
  rename1 `fn.fn_blocks = entry::rest` >>
  pop_assum kall_tac >>
  Induct_on `rest` >> simp[sublist_refl] >> gen_tac >>
  irule sublist_append_pair >> simp[] >>
  irule fmp_prune_kept_block_projection_sublist >> simp[]
QED

Triviality fmp_prune_delete_ids_distinct:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_inst_ids_distinct fn ==>
  fn_inst_ids_distinct fn'
Proof
  strip_tac >>
  drule_then (qspec_then `\i. [i.inst_id]` mp_tac)
    fmp_prune_delete_projection_sublist >>
  `!xs. FLAT (MAP (\i. [i.inst_id]) xs) = MAP (\i. i.inst_id) xs` by
    (Induct >> simp[]) >>
  fs[fn_inst_ids_distinct_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_map_id] >>
  metis_tac[sublist_ALL_DISTINCT]
QED

Theorem fmp_prune_delete_block_positions:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks ==>
  LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\
  !q. q < LENGTH fn.fn_blocks ==>
      EL q fn'.fn_blocks =
        fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn))
          param removed (EL q fn.fn_blocks)
Proof
  Cases_on `fn.fn_blocks` >> simp[fmp_prune_delete_blocks] >>
  rpt strip_tac >> Cases_on `q` >> gvs[EL_MAP]
QED

Triviality fmp_prune_delete_block_graph:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  (!bb. MEM bb fn.fn_blocks ==> bb_well_formed bb) ==>
  MAP (\bb. (bb.bb_label, bb_succs bb)) fn'.fn_blocks =
    MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks
Proof
  strip_tac >> dxrule_then strip_assume_tac fmp_prune_delete_block_positions >>
  simp[Once LIST_EQ_REWRITE] >> qx_gen_tac `q` >> strip_tac >>
  `bb_well_formed (EL q fn.fn_blocks)` by simp[EL_MEM] >>
  simp[EL_MAP, fmp_prune_kept_block_succs] >> simp[fmp_prune_kept_block_def]
QED

Triviality fmp_prune_delete_blocks_wf_prefix:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  (!bb. MEM bb fn.fn_blocks ==> bb_well_formed bb) ==>
  (!bb. MEM bb fn'.fn_blocks ==> bb_well_formed bb) /\
  (fn_pseudos_prefix fn ==> fn_pseudos_prefix fn')
Proof
  strip_tac >> dxrule_then strip_assume_tac fmp_prune_delete_block_positions >>
  `!q. q < LENGTH fn.fn_blocks ==>
       bb_well_formed (EL q fn'.fn_blocks) /\
       (pseudos_prefix (EL q fn.fn_blocks) ==> pseudos_prefix (EL q fn'.fn_blocks))` by
    (rpt strip_tac >>
     `bb_well_formed (EL q fn.fn_blocks)` by simp[EL_MEM] >>
     drule_all_then (qspecl_then [`LENGTH (fn_user_param_insts fn)`, `q = 0`]
                        strip_assume_tac) fmp_prune_kept_block_wf_prefix >>
     simp[]) >>
  conj_tac
  >- (simp[MEM_EL, PULL_EXISTS] >> metis_tac[]) >>
  simp[fn_pseudos_prefix_def, MEM_EL, PULL_EXISTS] >> metis_tac[]
QED

Triviality fmp_prune_graph_conditions:
  fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  fn_reachable fn' = fn_reachable fn /\
  (HD fn'.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label ==>
  (fn_succs_closed fn ==> fn_succs_closed fn') /\
  (first_block_no_preds fn ==> first_block_no_preds fn') /\
  (all_reachable fn ==> all_reachable fn')
Proof
  strip_tac >>
  `!g. fn_succs_closed g <=> !a b. fn_cfg_edge g a b ==> MEM b (fn_labels g)` by
    (simp[fn_succs_closed_def, fn_cfg_edge_def, PULL_EXISTS] >> metis_tac[]) >>
  `!g. first_block_no_preds g <=> !a. ~fn_cfg_edge g a (HD g.fn_blocks).bb_label` by
    (simp[unitShapeDefsTheory.first_block_no_preds_def, fn_cfg_edge_def, EVERY_MEM] >>
     metis_tac[]) >>
  `!g. all_reachable g <=> !l. MEM l (fn_labels g) ==> fn_reachable g l` by
    simp[cfgWfTheory.all_reachable_def, fn_labels_def, MEM_MAP, PULL_EXISTS] >>
  simp[]
QED

Theorem fmp_prune_delete_geometry:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  wf_function fn /\ param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed ==>
  wf_function fn' /\ fn_labels fn' = fn_labels fn /\
  fn_entry_label fn' = fn_entry_label fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_reachable fn' = fn_reachable fn /\
  fn_dominates fn' = fn_dominates fn /\
  (first_block_no_preds fn ==> first_block_no_preds fn') /\
  (fn_pseudos_prefix fn ==> fn_pseudos_prefix fn') /\
  (all_reachable fn ==> all_reachable fn')
Proof
  strip_tac >>
  qpat_x_assum `wf_function fn` (strip_assume_tac o REWRITE_RULE [wf_function_def]) >>
  drule_all_then (fn th =>
    strip_assume_tac (MATCH_MP makeSsaCurrentCfgTheory.succs_map_cfg_edge th) >>
    assume_tac (SIMP_RULE bool_ss [makeSsaCurrentCfgTheory.block_succs_map_labels,
                                  GSYM fn_labels_def]
      (AP_TERM ``MAP (FST : string # string list -> string)`` th)))
    fmp_prune_delete_block_graph >>
  drule_all_then strip_assume_tac fmp_prune_delete_blocks_wf_prefix >>
  drule_all_then assume_tac fmp_prune_delete_ids_distinct >>
  `fn.fn_blocks <> []` by fs[fn_has_entry_def] >>
  `fn'.fn_blocks <> [] /\ (HD fn'.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> gvs[fmp_prune_delete_blocks, fmp_prune_kept_block_def]) >>
  qpat_x_assum `fn'.fn_blocks = _` kall_tac >>
  `fn_reachable fn' = fn_reachable fn /\ fn_dominates fn' = fn_dominates fn` by
    (fs[FUN_EQ_THM] >> metis_tac[makeSsaCurrentWfSsaTheory.current_wf_cfg_dominance]) >>
  drule_all_then strip_assume_tac fmp_prune_graph_conditions >>
  simp[wf_function_def, fn_has_entry_def]
QED

(* ===== Static instruction and parameter restrictions ===== *)

Theorem fmp_prune_kept_inst_static_at:
  (inst_wf i ==> inst_wf (fmp_prune_kept_inst first n i)) /\
  (inst_shape_ok_at shape i ==> inst_shape_ok_at shape (fmp_prune_kept_inst first n i)) /\
  (MEM (Label l) (fmp_prune_kept_inst first n i).inst_operands ==>
   MEM (Label l) i.inst_operands)
Proof
  reverse (Cases_on `first`) >- simp[fmp_prune_kept_inst_def] >>
  Cases_on `i.inst_opcode = RETPC_PARAM` >>
  gvs[fmp_prune_kept_inst_def, set_param_index_def] >>
  simp[inst_wf_def] >> strip_tac >>
  irule inst_shape_ok_at_from_o1 >>
  simp[unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.is_read0_opcode_def,
       unitShapeDefsTheory.label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem fmp_prune_kept_inst_static:
  (inst_wf i ==> inst_wf (fmp_prune_kept_inst first n i)) /\
  (inst_shape_ok i ==> inst_shape_ok (fmp_prune_kept_inst first n i)) /\
  (MEM (Label l) (fmp_prune_kept_inst first n i).inst_operands ==>
   MEM (Label l) i.inst_operands)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_kept_inst_static_at))
QED

Triviality fmp_prune_delete_inst_origin:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  MEM j (fn_insts fn') ==>
  ?i first. MEM i (fn_insts fn) /\
            j = fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i
Proof
  strip_tac >> Cases_on `fn.fn_blocks` >>
  gvs[fmp_prune_delete_blocks] >>
  qpat_x_assum `MEM j (fn_insts fn')` mp_tac >>
  simp[fn_insts_def, fn_insts_blocks_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[fmp_prune_kept_block_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Triviality fmp_prune_delete_every:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  EVERY P (fn_insts fn) /\
  (!first i. P i ==> P (fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i)) ==>
  EVERY P (fn_insts fn')
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac fmp_prune_delete_inst_origin >>
  metis_tac[]
QED

Triviality fmp_prune_delete_block_static:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks ==>
  (first_block_no_phi fn ==> first_block_no_phi fn') /\
  (EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks) ==>
   EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn'.fn_blocks))
Proof
  strip_tac >> Cases_on `fn.fn_blocks` >> gvs[fmp_prune_delete_blocks] >>
  simp[first_block_no_phi_def, fmp_prune_kept_block_def, no_param_insts_def,
       EVERY_MAP, EVERY_MEM, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality fmp_prune_delete_label_static_at:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\
  fn_invoke_ok names fn /\ fn_label_refs_ok_at shape fn ==>
  fn_invoke_ok names fn' /\ fn_label_refs_ok_at shape fn'
Proof
  strip_tac >> conj_tac
  >- (simp[fn_invoke_ok_def] >> rpt strip_tac >>
      drule_all_then strip_assume_tac fmp_prune_delete_inst_origin >>
      gvs[] >> simp[fmp_prune_kept_inst_def] >>
      metis_tac[fn_invoke_ok_def]) >>
  fs[fn_label_refs_ok_at_cases] >> rpt strip_tac >>
  drule_all_then strip_assume_tac fmp_prune_delete_inst_origin >>
  gvs[] >>
  Cases_on `first /\ i.inst_opcode = RETPC_PARAM` >>
  gvs[fmp_prune_kept_inst_def, set_param_index_def] >> metis_tac[]
QED

Triviality fmp_prune_delete_label_static:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\
  fn_invoke_ok names fn /\ fn_label_refs_ok fn ==>
  fn_invoke_ok names fn' /\ fn_label_refs_ok fn'
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [fn_label_refs_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_prune_delete_label_static_at))
QED

Triviality fmp_prune_delete_entry_static:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn'.fn_name = fn.fn_name /\ o1_fn_shape ctx fn ==>
  (ctx.ctx_entry = SOME fn'.fn_name ==>
   entry_fn_no_return fn' /\ entry_fn_no_params fn') /\
  (ctx.ctx_entry <> SOME fn'.fn_name ==>
   EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts fn'))
Proof
  simp[o1_fn_shape_def, entry_fn_no_return_def, entry_fn_no_params_def] >>
  rpt strip_tac >> irule fmp_prune_delete_every >> simp[] >> metis_tac[]
QED

Theorem fmp_prune_delete_static:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\ fn'.fn_name = fn.fn_name /\
  o1_fn_shape ctx fn ==>
  fn_inst_wf fn' /\ EVERY inst_shape_ok (fn_insts fn') /\
  first_block_no_phi fn' /\ fn_invoke_ok (ctx_fn_names ctx) fn' /\
  fn_label_refs_ok fn' /\ no_dret fn' /\
  (ctx.ctx_entry = SOME fn'.fn_name ==>
   entry_fn_no_return fn' /\ entry_fn_no_params fn') /\
  (ctx.ctx_entry <> SOME fn'.fn_name ==>
   EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts fn')) /\
  (EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
   EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn')) /\
  (EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks) ==>
   EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn'.fn_blocks))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac fmp_prune_delete_entry_static >>
  drule_then strip_assume_tac fmp_prune_delete_block_static >>
  qpat_x_assum `o1_fn_shape ctx fn`
    (strip_assume_tac o REWRITE_RULE [o1_fn_shape_def]) >>
  drule_all_then strip_assume_tac fmp_prune_delete_label_static >>
  simp[fmpStepStructuralTheory.fn_inst_wf_fn_insts] >>
  conj_tac
  >- (irule fmp_prune_delete_every >>
      metis_tac[fmpStepStructuralTheory.fn_inst_wf_fn_insts, fmp_prune_kept_inst_static]) >>
  conj_tac
  >- (irule fmp_prune_delete_every >> metis_tac[unitShapeDefsTheory.fn_shape_ok_def,
                                              fmp_prune_kept_inst_static]) >>
  conj_tac
  >- (fs[dretDesugarDefsTheory.no_dret_def] >> rpt strip_tac >>
      drule_all_then strip_assume_tac fmp_prune_delete_inst_origin >>
      gvs[]) >>
  strip_tac >> irule fmp_prune_delete_every >> simp[] >> metis_tac[]
QED

(* ===== Canonical parameter layout ===== *)

Theorem fmp_prune_keep_other_opcode:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  ~MEM i.inst_opcode [FMP_PARAM; ASSIGN; PHI] ==>
  fmp_prune_keep first param removed i
Proof
  rw[fmp_prune_keep_def, EVERY_MEM, MEM] >>
  CCONTR_TAC >> gvs[] >> first_x_assum drule >> simp[]
QED

Triviality fmp_prune_canonical_users:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  EVERY (\i. i.inst_opcode = PARAM) users ==>
  MAP (fmp_prune_kept_inst T n)
    (FILTER (fmp_prune_keep T param removed) users) = users
Proof
  strip_tac >>
  `FILTER (fmp_prune_keep T param removed) users = users` by
    (simp[FILTER_EQ_ID, EVERY_MEM] >> rpt strip_tac >>
     irule fmp_prune_keep_other_opcode >> fs[EVERY_MEM]) >>
  `MAP (fmp_prune_kept_inst T n) users = MAP I users` suffices_by simp[] >>
  fs[listTheory.MAP_EQ_f, fmp_prune_kept_inst_def, EVERY_MEM]
QED

Triviality fmp_prune_no_param_insts:
  no_param_insts insts ==>
  no_param_insts (MAP (fmp_prune_kept_inst first n)
                     (FILTER (fmp_prune_keep first param removed) insts))
Proof
  simp[no_param_insts_def, EVERY_MAP, EVERY_FILTER, EVERY_MEM]
QED

Triviality fmp_prune_canonical_suffix:
  param.inst_opcode = FMP_PARAM /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed /\
  (retpc = [] \/ ?i. retpc = [i] /\ i.inst_opcode = RETPC_PARAM) /\
  param_insts_from k retpc /\ no_param_insts tail_insts ==>
  canonical_entry_params_from n
    (MAP (fmp_prune_kept_inst T n) (FILTER (fmp_prune_keep T param removed) retpc) ++
     MAP (fmp_prune_kept_inst T n) (FILTER (fmp_prune_keep T param removed) tail_insts))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.SPECL [`n`, `[]`] canonical_entry_params_from_hidden_suffix)) >>
  simp[fmp_prune_no_param_insts] >>
  gvs[param_insts_from_def, param_inst_at_def] >>
  `fmp_prune_keep T param removed i` by (irule fmp_prune_keep_other_opcode >> simp[]) >>
  simp[fmp_prune_kept_inst_def, set_param_index_def,
       param_insts_from_def, param_inst_at_def, is_param_opcode_iff]
QED

Theorem fmp_prune_delete_canonical:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  canonical_param_prefix fn /\ fn_hidden_fmp_param fn = SOME param /\
  EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed ==>
  canonical_param_prefix fn'
Proof
  strip_tac >>
  drule (iffLR canonical_param_prefix_iff) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  rename1 `no_param_insts tail_insts` >>
  `fn_user_param_insts fn = users /\
   OPTION_TO_LIST (fn_hidden_fmp_param fn) = fmp /\
   OPTION_TO_LIST (fn_retpc_param fn) = retpc /\
   LENGTH (fn_user_param_insts fn) = LENGTH users` by
    (irule canonical_param_prefix_queries >> metis_tac[]) >>
  `fmp = [param]` by
    (qpat_x_assum `OPTION_TO_LIST (fn_hidden_fmp_param fn) = fmp` mp_tac >>
     simp[OPTION_TO_LIST_def, EQ_SYM_EQ]) >>
  qpat_x_assum `fmp = [param]` SUBST_ALL_TAC >>
  `param.inst_opcode = FMP_PARAM` by
    (qpat_x_assum `[param] = [] \/ _` mp_tac >> simp[]) >>
  `param_insts_from 0 users /\ param_insts_from (SUC (LENGTH users)) retpc` by
    (qpat_x_assum `param_insts_from 0 _` mp_tac >>
     simp[param_insts_from_append, param_insts_from_def, ADD1]) >>
  simp[canonical_param_prefix_def, fmp_prune_delete_blocks,
       fmp_prune_kept_block_def, EVERY_MAP] >>
  conj_tac
  >- (simp[FILTER_APPEND_DISTRIB, MAP_APPEND, fmp_prune_canonical_users] >>
      `~fmp_prune_keep T param removed param` by simp[fmp_prune_keep_def] >>
      simp[] >> pure_rewrite_tac[GSYM APPEND_ASSOC] >>
      irule canonical_entry_params_from_prepend_users >> simp[] >>
      irule fmp_prune_canonical_suffix >> simp[] >>
      qexists_tac `SUC (LENGTH users)` >> simp[]) >>
  qpat_x_assum `EVERY (\bb. no_param_insts bb.bb_instructions) rest` mp_tac >>
  simp[EVERY_MEM] >> metis_tac[fmp_prune_no_param_insts]
QED

(* ===== SSA availability ===== *)

Triviality fmp_prune_ssa_kept_index:
  i < LENGTH bb.bb_instructions /\
  fmp_prune_keep first param removed (EL i bb.bb_instructions) ==>
  fmp_prune_index first param removed bb.bb_instructions i <
    LENGTH (fmp_prune_kept_block first n param removed bb).bb_instructions /\
  EL (fmp_prune_index first param removed bb.bb_instructions i)
    (fmp_prune_kept_block first n param removed bb).bb_instructions =
    fmp_prune_kept_inst first n (EL i bb.bb_instructions)
Proof
  strip_tac >>
  drule_all_then assume_tac passSharedPropsTheory.filter_take_lt >>
  drule_all_then assume_tac passSharedPropsTheory.filter_take_el >>
  simp[fmp_prune_kept_block_def, fmp_prune_index_def, EL_MAP]
QED

Theorem fmp_prune_ssa_kept_order:
  i < j /\ j < LENGTH bb.bb_instructions /\
  fmp_prune_keep first param removed (EL i bb.bb_instructions) /\
  fmp_prune_keep first param removed (EL j bb.bb_instructions) ==>
  fmp_prune_index first param removed bb.bb_instructions i <
    fmp_prune_index first param removed bb.bb_instructions j /\
  fmp_prune_index first param removed bb.bb_instructions i <
    LENGTH (fmp_prune_kept_block first n param removed bb).bb_instructions /\
  fmp_prune_index first param removed bb.bb_instructions j <
    LENGTH (fmp_prune_kept_block first n param removed bb).bb_instructions /\
  EL (fmp_prune_index first param removed bb.bb_instructions i)
    (fmp_prune_kept_block first n param removed bb).bb_instructions =
    fmp_prune_kept_inst first n (EL i bb.bb_instructions) /\
  EL (fmp_prune_index first param removed bb.bb_instructions j)
    (fmp_prune_kept_block first n param removed bb).bb_instructions =
    fmp_prune_kept_inst first n (EL j bb.bb_instructions)
Proof
  strip_tac >> `i < LENGTH bb.bb_instructions` by decide_tac >>
  simp[] >> conj_tac
  >- (`fmp_prune_index first param removed bb.bb_instructions (SUC i) <=
       fmp_prune_index first param removed bb.bb_instructions j` by
        (irule fmp_prune_index_mono >> decide_tac) >>
      drule_all_then assume_tac passSharedPropsTheory.filter_take_keep >>
      fs[fmp_prune_index_def] >> decide_tac) >>
  metis_tac[fmp_prune_ssa_kept_index]
QED

Triviality fmp_prune_kept_block_label[simp]:
  (fmp_prune_kept_block first n param removed bb).bb_label = bb.bb_label
Proof
  simp[fmp_prune_kept_block_def]
QED

Triviality fmp_prune_same_block_order:
  fmp_prune_keep first param removed def_inst /\
  (!use_inst. target = SOME use_inst ==> fmp_prune_keep first param removed use_inst) /\
  (case target of NONE => T | SOME use_inst =>
    ?i j. i < j /\ j < LENGTH bb.bb_instructions /\
          EL i bb.bb_instructions = def_inst /\ EL j bb.bb_instructions = use_inst) ==>
  case OPTION_MAP (fmp_prune_kept_inst first n) target of NONE => T | SOME use_inst =>
    ?i j. i < j /\ j < LENGTH (fmp_prune_kept_block first n param removed bb).bb_instructions /\
          EL i (fmp_prune_kept_block first n param removed bb).bb_instructions =
            fmp_prune_kept_inst first n def_inst /\
          EL j (fmp_prune_kept_block first n param removed bb).bb_instructions = use_inst
Proof
  Cases_on `target` >> simp[] >> strip_tac >>
  `fmp_prune_keep first param removed (EL i bb.bb_instructions) /\
   fmp_prune_keep first param removed (EL j bb.bb_instructions)` by simp[] >>
  drule_all_then (qspec_then `n` mp_tac) fmp_prune_ssa_kept_order >>
  simp[] >> strip_tac >>
  qexistsl_tac [`fmp_prune_index first param removed bb.bb_instructions i`,
                `fmp_prune_index first param removed bb.bb_instructions j`] >> simp[]
QED

Theorem fmp_prune_available_survives:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  ALL_DISTINCT (fn_labels fn) /\ fn_dominates fn' = fn_dominates fn /\
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] /\
  q < LENGTH fn.fn_blocks /\ def_available_at fn (EL q fn.fn_blocks) target v /\
  ~MEM v (fmp_prune_chain_vars fn root) /\
  (!i. target = SOME i ==> fmp_prune_keep (q = 0) param removed i) ==>
  def_available_at fn' (EL q fn'.fn_blocks)
    (OPTION_MAP (fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))) target) v
Proof
  strip_tac >> dxrule_then strip_assume_tac fmp_prune_delete_block_positions >>
  qpat_x_assum `def_available_at _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
  rename1 `MEM db fn.fn_blocks` >> rename1 `MEM di db.bb_instructions` >>
  qpat_x_assum `MEM db fn.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `db = EL p fn.fn_blocks` >>
  `fmp_prune_keep (p = 0) param removed di` by
    (irule fmp_prune_keep_output >> metis_tac[]) >>
  rewrite_tac[def_available_at_def] >>
  qexistsl_tac [`EL p fn'.fn_blocks`,
                `fmp_prune_kept_inst (p = 0) (LENGTH (fn_user_param_insts fn)) di`] >>
  `MEM (EL p fn'.fn_blocks) fn'.fn_blocks` by simp[EL_MEM] >> simp[] >>
  conj_tac >- (simp[fmp_prune_kept_block_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  conj_tac >- gvs[] >>
  strip_tac >>
  `p = q` by
    (`(EL p fn.fn_blocks).bb_label = (EL q fn.fn_blocks).bb_label` by
       (qpat_x_assum `fmp_prune_kept_block (p = 0) _ _ _ _ = _`
          (mp_tac o AP_TERM ``\(b:basic_block). b.bb_label``) >> simp[]) >>
     qpat_x_assum `ALL_DISTINCT (fn_labels fn)` mp_tac >>
     simp[fn_labels_def, EL_ALL_DISTINCT_EL_EQ, EL_MAP] >>
     disch_then (qspecl_then [`p`, `q`] mp_tac) >> simp[]) >>
  gvs[] >> irule (SIMP_RULE (srw_ss()) [] fmp_prune_same_block_order) >> simp[]
QED

Triviality fmp_prune_phi_uses_survive:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  ALL_DISTINCT (fn_labels fn) /\ fn_dominates fn' = fn_dominates fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] /\
  q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
  fmp_prune_keep (q = 0) param removed i /\
  phi_edge_uses_wf fn (EL q fn.fn_blocks) i ==>
  phi_edge_uses_wf fn' (EL q fn'.fn_blocks) i
Proof
  strip_tac >>
  `LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\
   !p. p < LENGTH fn.fn_blocks ==>
       (EL p fn'.fn_blocks).bb_label = (EL p fn.fn_blocks).bb_label` by
    (drule_then strip_assume_tac fmp_prune_delete_block_positions >> simp[]) >>
  qpat_x_assum `phi_edge_uses_wf _ _ _`
    (strip_assume_tac o REWRITE_RULE [phi_edge_uses_wf_def]) >>
  simp[phi_edge_uses_wf_def] >> rpt strip_tac >>
  qpat_x_assum `!pred v. MEM (pred,v) _ ==> _`
    (qspecl_then [`pred`, `v`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `MEM pred_bb fn.fn_blocks` >>
  qpat_x_assum `MEM pred_bb fn.fn_blocks` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  rename1 `pred_bb = EL r fn.fn_blocks` >>
  qexists_tac `EL r fn'.fn_blocks` >>
  `MEM (EL r fn'.fn_blocks) fn'.fn_blocks` by simp[EL_MEM] >>
  simp[] >> conj_tac >- metis_tac[] >>
  `MEM (Var v) i.inst_operands` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  `~MEM v (fmp_prune_chain_vars fn root)` by
    metis_tac[fmp_prune_kept_read_outside_chain, EL_MEM] >>
  `def_available_at fn' (EL r fn'.fn_blocks)
     (OPTION_MAP (fmp_prune_kept_inst (r = 0) (LENGTH (fn_user_param_insts fn))) NONE) v`
    suffices_by (simp[] >> metis_tac[]) >>
  irule fmp_prune_available_survives >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

Theorem fmp_prune_delete_dominates_uses:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  ALL_DISTINCT (fn_labels fn) /\ fn_dominates fn' = fn_dominates fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] /\
  fn_inst_wf fn /\ def_dominates_uses fn ==>
  def_dominates_uses fn'
Proof
  strip_tac >>
  rewrite_tac[def_dominates_uses_def] >>
  map_every qx_gen_tac [`bb'`, `inst'`] >> strip_tac >>
  qpat_x_assum `MEM bb' fn'.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `bb' = EL q fn'.fn_blocks` >>
  `q < LENGTH fn.fn_blocks /\
   bb' = fmp_prune_kept_block (q = 0) (LENGTH (fn_user_param_insts fn))
           param removed (EL q fn.fn_blocks)` by
    (drule_then strip_assume_tac fmp_prune_delete_block_positions >> gvs[]) >>
  `?i. inst' = fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn)) i /\
       fmp_prune_keep (q = 0) param removed i /\
       MEM i (EL q fn.fn_blocks).bb_instructions` by
    (qpat_x_assum `MEM inst' bb'.bb_instructions` mp_tac >>
     simp[fmp_prune_kept_block_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  qpat_x_assum `bb' = fmp_prune_kept_block _ _ _ _ _` kall_tac >>
  qpat_x_assum `bb' = EL q fn'.fn_blocks` SUBST_ALL_TAC >>
  qpat_x_assum `def_dominates_uses fn` (mp_tac o REWRITE_RULE [def_dominates_uses_def]) >>
  disch_then (qspecl_then [`EL q fn.fn_blocks`, `i`] mp_tac) >> simp[EL_MEM] >>
  Cases_on `i.inst_opcode = PHI` >> simp[]
  >- (strip_tac >>
      `fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn)) i = i` by
        simp[fmp_prune_kept_inst_def] >>
      `phi_edge_uses_wf fn' (EL q fn'.fn_blocks) i` suffices_by simp[] >>
      irule fmp_prune_phi_uses_survive >> metis_tac[]) >>
  strip_tac >> qx_gen_tac `v` >> strip_tac >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
  `MEM (Var v) i.inst_operands` by fs[] >>
  `~MEM v (fmp_prune_chain_vars fn root)` by
    metis_tac[fmp_prune_kept_read_outside_chain, EL_MEM] >>
  qsuff_tac `def_available_at fn' (EL q fn'.fn_blocks)
    (OPTION_MAP (fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))) (SOME i)) v`
  >- simp[] >>
  irule fmp_prune_available_survives >> metis_tac[optionTheory.SOME_11]
QED

(* ===== Full and reachable copy/PHI closure ===== *)

Triviality fmp_prune_view_inst_positions:
  MEM j (fn_insts (if r then reachable_fn fn else fn)) <=>
  ?q i. q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
        (r ==> fn_reachable fn (EL q fn.fn_blocks).bb_label) /\
        j = (if r then reachable_inst fn (EL q fn.fn_blocks).bb_label i else i)
Proof
  Cases_on `r`
  >- (simp[unitShapeDefsTheory.MEM_reachable_fn_insts] >>
      simp[SimpLHS, Once MEM_EL] >> metis_tac[]) >>
  simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
  simp[SimpLHS, Once MEM_EL] >> metis_tac[]
QED

Triviality fmp_prune_reachable_inst_kept:
  reachable_preds fn' l = reachable_preds fn l ==>
  reachable_inst fn' l (fmp_prune_kept_inst first n i) =
  fmp_prune_kept_inst first n (reachable_inst fn l i)
Proof
  Cases_on `i.inst_opcode = PHI`
  >- simp[unitShapeDefsTheory.reachable_inst_def, fmp_prune_kept_inst_def] >>
  simp[unitShapeDefsTheory.reachable_inst_fields]
QED

Theorem fmp_prune_view_inst_image:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  fn_reachable fn' = fn_reachable fn ==>
  (MEM j (fn_insts (if r then reachable_fn fn' else fn')) <=>
   ?q i. q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
         fmp_prune_keep (q = 0) param removed i /\
         (r ==> fn_reachable fn (EL q fn.fn_blocks).bb_label) /\
         j = fmp_prune_kept_inst (q = 0) (LENGTH (fn_user_param_insts fn))
               (if r then reachable_inst fn (EL q fn.fn_blocks).bb_label i else i))
Proof
  strip_tac >> dxrule_then strip_assume_tac fmp_prune_delete_block_positions >>
  `!l. reachable_preds fn' l = reachable_preds fn l` by
    fs[unitShapeDefsTheory.reachable_preds_def, GSYM fn_labels_def] >>
  `!l first n i. reachable_inst fn' l (fmp_prune_kept_inst first n i) =
                 fmp_prune_kept_inst first n (reachable_inst fn l i)` by
    (rpt gen_tac >> irule fmp_prune_reachable_inst_kept >> simp[]) >>
  simp[Once fmp_prune_view_inst_positions] >>
  Cases_on `r` >>
  simp[SF CONJ_ss, fmp_prune_kept_block_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality fmp_prune_kept_view_safe:
  fmp_prune_dead_chain fn root = SOME removed /\
  q < LENGTH fn.fn_blocks /\ MEM i (EL q fn.fn_blocks).bb_instructions /\
  fmp_prune_keep (q = 0) param removed i /\
  MEM (Var v) (if r then reachable_inst fn (EL q fn.fn_blocks).bb_label i
                    else i).inst_operands ==>
  ~MEM v (fmp_prune_chain_vars fn root)
Proof
  Cases_on `r` >> simp[] >> strip_tac >>
  imp_res_tac unitShapeDefsTheory.reachable_inst_fields >>
  metis_tac[fmp_prune_kept_read_outside_chain, EL_MEM]
QED

Theorem fmp_prune_delete_view_origin:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  fn_reachable fn' = fn_reachable fn /\
  fmp_prune_dead_chain fn root = SOME removed ==>
  !r j. MEM j (fn_insts (if r then reachable_fn fn' else fn')) ==>
    ?i0 first. MEM i0 (fn_insts (if r then reachable_fn fn else fn)) /\
      j = fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i0 /\
      (!v. MEM (Var v) i0.inst_operands ==> ~MEM v (fmp_prune_chain_vars fn root))
Proof
  strip_tac >> drule_all_then assume_tac fmp_prune_view_inst_image >>
  rpt gen_tac >> simp[] >> strip_tac >>
  qexistsl [`if r then reachable_inst fn (EL q fn.fn_blocks).bb_label i else i`, `q = 0`] >>
  conj_tac >- (simp[Once fmp_prune_view_inst_positions] >> metis_tac[]) >>
  simp[] >> metis_tac[fmp_prune_kept_view_safe]
QED

(* Select a retained writer of a value outside the dead chain.  Test keep
   on the original record, not on its reachable PHI projection. *)
Triviality fmp_prune_view_writer_lands:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  fn_reachable fn' = fn_reachable fn /\
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] ==>
  !r i0 v. MEM i0 (fn_insts (if r then reachable_fn fn else fn)) /\
           MEM v i0.inst_outputs /\ ~MEM v (fmp_prune_chain_vars fn root) ==>
    ?first. MEM (fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i0)
               (fn_insts (if r then reachable_fn fn' else fn')) /\
            (!w. MEM (Var w) i0.inst_operands ==> ~MEM w (fmp_prune_chain_vars fn root))
Proof
  strip_tac >> drule_all_then assume_tac fmp_prune_view_inst_image >>
  rpt gen_tac >> simp[Once fmp_prune_view_inst_positions] >> strip_tac >>
  `MEM v i.inst_outputs` by
    (Cases_on `r` >> gvs[unitShapeDefsTheory.reachable_inst_fields]) >>
  `fmp_prune_keep (q = 0) param removed i` by metis_tac[fmp_prune_keep_output] >>
  qexists_tac `q = 0` >> conj_tac
  >- (simp[] >> qexistsl [`q`, `i`] >> simp[]) >>
  metis_tac[fmp_prune_kept_view_safe]
QED

Triviality fmp_prune_copy_phi_backward:
  (!j. MEM j (fn_insts dst) ==>
       ?i first. MEM i (fn_insts src) /\ j = fmp_prune_kept_inst first n i) ==>
  !v. copy_phi_var origin dst v ==> copy_phi_var origin src v
Proof
  strip_tac >> match_mp_tac fmpStepRetpcShapeTheory.copy_phi_var_seed_transport >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac `i` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  gvs[] >> fs[fmp_prune_kept_inst_def]
QED

Triviality fmp_prune_copy_phi_forward:
  (!i v. MEM i (fn_insts src) /\ MEM v i.inst_outputs /\ ~MEM v dead_vars ==>
         ?first. MEM (fmp_prune_kept_inst first n i) (fn_insts dst) /\
                 (!w. MEM (Var w) i.inst_operands ==> ~MEM w dead_vars)) ==>
  !origin v. ~MEM v dead_vars /\ copy_phi_var origin src v ==> copy_phi_var origin dst v
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_then (qspec_then `\w. ~MEM w dead_vars ==> copy_phi_var origin dst w` mp_tac)
    fmpStepClosureTheory.copy_phi_upper_bound_sound >> simp[] >>
  disch_then irule >> simp[fmpStepClosureTheory.copy_phi_upper_bound_def] >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  rename1 `copy_phi_var origin dst out` >> rename1 `MEM inst (fn_insts src)` >>
  qpat_assum `!i v. _` (qspecl_then [`inst`, `out`] mp_tac) >> simp[] >> strip_tac
  >- (irule unitShapeDefsTheory.copy_phi_var_seed >>
      qexists_tac `fmp_prune_kept_inst first n inst` >> simp[])
  >- (rename1 `inst.inst_operands = [Var inp]` >>
      irule unitShapeDefsTheory.copy_phi_var_assign >>
      qexistsl [`inst`, `inp`] >> fs[fmp_prune_kept_inst_def]) >>
  rename1 `MEM (Var inp) inst.inst_operands` >>
  `~MEM inp dead_vars` by (first_x_assum irule >> simp[]) >>
  irule unitShapeDefsTheory.copy_phi_var_phi >>
  qexistsl [`inst`, `inp`] >> fs[fmp_prune_kept_inst_def]
QED

Theorem fmp_prune_delete_copy_phi_vars:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  fn_reachable fn' = fn_reachable fn /\
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] ==>
  !r origin v.
    (copy_phi_var origin (if r then reachable_fn fn' else fn') v ==>
     copy_phi_var origin (if r then reachable_fn fn else fn) v) /\
    (~MEM v (fmp_prune_chain_vars fn root) /\
     copy_phi_var origin (if r then reachable_fn fn else fn) v ==>
     copy_phi_var origin (if r then reachable_fn fn' else fn') v)
Proof
  strip_tac >>
  mp_tac fmp_prune_delete_view_origin >> simp[] >> strip_tac >>
  mp_tac fmp_prune_view_writer_lands >> simp[] >> strip_tac >>
  rpt gen_tac >> conj_tac >> strip_tac
  >- (drule_at Any fmp_prune_copy_phi_backward >> disch_then irule >>
      qexists_tac `LENGTH (fn_user_param_insts fn)` >> metis_tac[]) >>
  drule_at Any fmp_prune_copy_phi_forward >> disch_then irule >>
  qexistsl [`fmp_prune_chain_vars fn root`, `LENGTH (fn_user_param_insts fn)`] >>
  simp[] >> metis_tac[]
QED

(* A RETPC index edit cannot introduce a variable operand. *)
Triviality fmp_prune_kept_inst_read_identity:
  MEM (Var v) (fmp_prune_kept_inst first n i).inst_operands ==>
  fmp_prune_kept_inst first n i = i
Proof
  rw[fmp_prune_kept_inst_def, set_param_index_def]
QED

Triviality fmp_prune_reachable_retpc:
  retpc_shape_ok fn /\
  (!j. MEM j (fn_insts (reachable_fn fn')) ==>
     ?i first. MEM i (fn_insts (reachable_fn fn)) /\
       j = fmp_prune_kept_inst first n i /\
       (!v. MEM (Var v) i.inst_operands ==> ~MEM v dead_vars)) /\
  (!v. retpc_var (reachable_fn fn') v ==> retpc_var (reachable_fn fn) v) /\
  (!v. ~MEM v dead_vars /\ retpc_var (reachable_fn fn) v ==>
       retpc_var (reachable_fn fn') v) ==>
  (!j. MEM j (fn_insts (reachable_fn fn')) /\
       MEM j.inst_opcode [RET; RETFMP; DRET] ==>
       ?front v. j.inst_operands = front ++ [Var v] /\
                 retpc_var (reachable_fn fn') v) /\
  (!j x y. MEM j (fn_insts (reachable_fn fn')) /\ j.inst_opcode = PHI /\
       MEM (Var x) j.inst_operands /\ MEM (Var y) j.inst_operands /\
       retpc_var (reachable_fn fn') x ==> retpc_var (reachable_fn fn') y)
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> qpat_assum `!j. MEM j _ ==> _` drule >> strip_tac >>
      `i.inst_opcode <> RETPC_PARAM` by (fs[] >> metis_tac[]) >>
      gvs[] >>
      qpat_x_assum `retpc_shape_ok fn` mp_tac >>
      simp[unitShapeDefsTheory.retpc_shape_ok_def] >> strip_tac >>
      qpat_x_assum `!inst. MEM inst (fn_insts (reachable_fn fn)) /\ _ ==> _`
        (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
      qexistsl [`front`, `x`] >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
  rpt strip_tac >> qpat_assum `!j. MEM j _ ==> _` drule >> strip_tac >> gvs[] >>
  fs[unitShapeDefsTheory.retpc_shape_ok_def] >> metis_tac[]
QED

Triviality fmp_prune_retpc_writer:
  retpc_shape_ok fn /\ MEM i (fn_insts fn) /\ MEM x i.inst_outputs /\ retpc_var fn x /\
  (!v. MEM (Var v) i.inst_operands ==> ~MEM v dead_vars) /\
  (!v. ~MEM v dead_vars /\ retpc_var fn v ==> retpc_var fn' v) ==>
  i.inst_opcode = RETPC_PARAM \/
  (i.inst_opcode = ASSIGN /\
   ?y. (fmp_prune_kept_inst first n i).inst_operands = [Var y] /\ retpc_var fn' y) \/
  (i.inst_opcode = PHI /\
   (?y. MEM (Var y) (fmp_prune_kept_inst first n i).inst_operands /\ retpc_var fn' y) /\
   (!y. MEM (Var y) (fmp_prune_kept_inst first n i).inst_operands ==> retpc_var fn' y))
Proof
  strip_tac >> Cases_on `i.inst_opcode = RETPC_PARAM` >> simp[] >>
  qpat_x_assum `retpc_shape_ok fn` mp_tac >>
  simp[unitShapeDefsTheory.retpc_shape_ok_def] >> strip_tac >>
  qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
    (qspecl_then [`i`, `x`] mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[MEM]
QED

Theorem fmp_prune_delete_opaque_shape:
  (!r j. MEM j (fn_insts (if r then reachable_fn fn' else fn')) ==>
     ?i first. MEM i (fn_insts (if r then reachable_fn fn else fn)) /\
       j = fmp_prune_kept_inst first n i /\
       (!v. MEM (Var v) i.inst_operands ==> ~MEM v dead_vars)) /\
  (!r origin v.
     (copy_phi_var origin (if r then reachable_fn fn' else fn') v ==>
      copy_phi_var origin (if r then reachable_fn fn else fn) v) /\
     (~MEM v dead_vars /\ copy_phi_var origin (if r then reachable_fn fn else fn) v ==>
      copy_phi_var origin (if r then reachable_fn fn' else fn') v)) /\
  fn_inst_ids_distinct fn' /\ opaque_use_ok fn /\ retpc_shape_ok fn /\
  (!inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
            MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x) ==>
  opaque_use_ok fn' /\ retpc_shape_ok fn' /\
  (!inst x. MEM inst (fn_insts fn') /\ inst.inst_opcode = DALLOCA /\
            MEM x inst.inst_outputs ==> ~gas_var fn' x /\ ~retpc_var fn' x)
Proof
  strip_tac >>
  qpat_x_assum `!r j. MEM j _ ==> _` (fn th =>
    qspec_then `T` assume_tac th >> qspec_then `F` assume_tac th) >>
  qpat_x_assum `!r origin v. _` (fn th =>
    qspecl_then [`T`, `RETPC_PARAM`] assume_tac th >>
    qspecl_then [`F`, `RETPC_PARAM`] assume_tac th >>
    qspecl_then [`F`, `GAS`] assume_tac th) >>
  fs[FORALL_AND_THM, GSYM unitShapeDefsTheory.retpc_var_def,
     GSYM unitShapeDefsTheory.gas_var_def] >> conj_tac
  >- (simp[unitShapeDefsTheory.opaque_use_ok_def] >> rpt strip_tac >>
      qpat_assum `!j. MEM j (fn_insts fn') ==> _` drule >> strip_tac >>
      `inst = i` by metis_tac[fmp_prune_kept_inst_read_identity] >>
      gvs[] >> metis_tac[unitShapeDefsTheory.opaque_use_ok_retpc_use]) >>
  reverse conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!j. MEM j (fn_insts fn') ==> _` drule >> strip_tac >>
      gvs[] >> metis_tac[]) >>
  drule_all_then strip_assume_tac fmp_prune_reachable_retpc >>
  rewrite_tac[unitShapeDefsTheory.retpc_shape_ok_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!j. MEM j (fn_insts fn') ==> _` drule >> strip_tac >>
      fs[] >> irule fmp_prune_retpc_writer >>
      qexistsl [`dead_vars`, `fn`, `x`] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >>
  reverse conj_tac >- (qexists_tac `fn'` >> simp[]) >>
  qpat_x_assum `!j. MEM j (fn_insts fn') ==> _`
    (fn th => qspec_then `i` mp_tac th >> qspec_then `j` mp_tac th) >>
  simp[] >> strip_tac >> strip_tac >> fs[] >>
  qpat_x_assum `retpc_shape_ok fn` mp_tac >>
  simp[unitShapeDefsTheory.retpc_shape_ok_def] >> metis_tac[]
QED

Theorem fmp_prune_delete_wf_ssa:
  fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
  ALL_DISTINCT (fn_labels fn) /\ fn_dominates fn' = fn_dominates fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  fmp_prune_dead_chain fn root = SOME removed /\ param.inst_outputs = [root] /\
  fn_inst_wf fn /\ wf_ssa fn ==>
  wf_ssa fn'
Proof
  simp[wf_ssa_def] >> strip_tac >> conj_tac
  >- (fs[ssa_form_def] >> irule sublist_ALL_DISTINCT >>
      qexists_tac `FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))` >> simp[] >>
      irule fmp_prune_delete_projection_sublist >> metis_tac[fmp_prune_kept_inst_fields]) >>
  drule_all_then ACCEPT_TAC fmp_prune_delete_dominates_uses
QED

Theorem fmp_prune_function_shape:
  !ctx ctx' fn fn' k.
    fmp_prune_function fn = SOME fn' /\ o1_fn_shape ctx fn /\
    ctx_fn_names ctx' = ctx_fn_names ctx /\ ctx'.ctx_entry = ctx.ctx_entry /\
    o1_fn_row k fn /\ 5 <= k ==>
    fn'.fn_name = fn.fn_name /\ fn_labels fn' = fn_labels fn /\
    o1_fn_shape ctx' fn' /\ o1_fn_row k fn' /\
    (canonical_param_prefix fn ==> canonical_param_prefix fn') /\
    (all_reachable fn ==> all_reachable fn')
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fmp_prune_function_cases
  >- (gvs[o1_fn_shape_def] >> first_assum ACCEPT_TAC) >>
  `fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks /\
   fn'.fn_name = fn.fn_name` by
    (qpat_assum `fn' = _` (fn th => simp[th]) >>
     Cases_on `fn.fn_blocks` >> simp[fmp_prune_delete_def]) >>
  qpat_x_assum `fn' = _` kall_tac >>
  drule_then (assume_tac o CONJUNCT1) fmp_prune_dead_outputs >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all_then strip_assume_tac fmp_prune_delete_geometry >>
  drule_all_then strip_assume_tac fmp_prune_delete_static >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (mp_tac fmp_prune_delete_view_origin >> simp[] >> strip_tac >>
      mp_tac fmp_prune_delete_copy_phi_vars >> simp[] >> strip_tac >>
      `opaque_use_ok fn' /\ retpc_shape_ok fn' /\
       (!inst x. MEM inst (fn_insts fn') /\ inst.inst_opcode = DALLOCA /\
                 MEM x inst.inst_outputs ==> ~gas_var fn' x /\ ~retpc_var fn' x)` by
        (irule fmp_prune_delete_opaque_shape >>
         conj_tac >- fs[wf_function_def] >>
         qexistsl [`fmp_prune_chain_vars fn root`, `fn`, `LENGTH (fn_user_param_insts fn)`] >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- (pure_rewrite_tac[LET_THM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
                      first_assum ACCEPT_TAC) >>
         fs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def] >>
         first_assum ACCEPT_TAC) >>
      qpat_x_assum `fn'.fn_blocks = _` kall_tac >>
      `fn_shape_ok fn'` by
        (qpat_x_assum `fn_labels fn' = _`
           (mp_tac o AP_TERM ``EVERY (\l. ~reserved_label l)``) >>
         pure_rewrite_tac[fn_labels_def, EVERY_MAP] >>
         fs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
      fs[o1_fn_shape_def] >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (`fn_inst_wf fn /\ ALL_DISTINCT (fn_labels fn)` by
        fs[o1_fn_shape_def, wf_function_def] >>
      `wf_ssa fn ==> wf_ssa fn'` by
        (strip_tac >> drule_all_then ACCEPT_TAC fmp_prune_delete_wf_ssa) >>
      `3 <= k /\ 4 <= k /\ ~(k <= 4) /\ ~(k <= 3)` by decide_tac >>
      qpat_x_assum `o1_fn_row k fn` mp_tac >>
      simp[o1_fn_row_def] >> metis_tac[]) >>
  conj_tac
  >- (strip_tac >> drule_all_then ACCEPT_TAC fmp_prune_delete_canonical) >>
  first_assum ACCEPT_TAC
QED
