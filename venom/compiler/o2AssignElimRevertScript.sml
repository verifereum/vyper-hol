Theory o2AssignElimRevert
Ancestors
  o2AssignElimStop o2AssignElimCopyRun o2AssignElimWindow
  contextCodegenRel contextCodegenRelProps assignElimDefs assignElimMap
  assignElimStructure o2AssignElimPtr venomWf venomWfProps venomInst
  venomFnInstsProofs venomInstructionPositionProps passSharedDefs
  lowerDloadConfiguredOrigins list rich_list finite_map arithmetic words

Overload ae_op[local] = ``\fn. subst_op_map (assign_elim_copies fn)``
Overload ae_inst[local] = ``\fn. subst_operands_map (assign_elim_copies fn)``
Overload ae_avail[local] = ``\fn bb n op.
  !v. op = Var v ==> def_available_at fn bb (SOME (EL n bb.bb_instructions)) v``
Overload ae_image[local] = ``\fn xs. MAP (ae_inst fn) (FILTER (\i. ~ae_deleted fn i) xs)``

Theorem ae_rf_operand_available[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  n < LENGTH bb.bb_instructions /\ (EL n bb.bb_instructions).inst_opcode <> PHI /\
  MEM op (EL n bb.bb_instructions).inst_operands ==> ae_avail fn bb n op
Proof
  rpt strip_tac >> irule def_on_all_paths_available >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses fn` (mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  disch_then (qspecl_then [`bb`,`EL n bb.bb_instructions`] mp_tac) >> simp[EL_MEM] >> metis_tac[]
QED

Theorem ae_rf_available_back[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  SUC n < LENGTH bb.bb_instructions /\ ae_avail fn bb (SUC n) op /\
  step_back_assign (EL n bb.bb_instructions) op = SOME a ==> ae_avail fn bb n a
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  Cases_on `op` >> gvs[step_back_assign_def] >> rename1 `Var u` >>
  Cases_on `MEM u (EL n bb.bb_instructions).inst_outputs` >> fs[]
  >- (gvs[AllCaseEqs()] >>
      `MEM (HD (EL n bb.bb_instructions).inst_operands) (EL n bb.bb_instructions).inst_operands` by
        (Cases_on `(EL n bb.bb_instructions).inst_operands` >> fs[]) >>
      mp_tac (Q.INST [`op` |-> `HD (EL n bb.bb_instructions).inst_operands`] ae_rf_operand_available) >> simp[]) >>
  rpt strip_tac >> gvs[] >> irule ae_available_earlier >> simp[] >>
  qexists_tac `SUC n` >> simp[] >> rpt strip_tac >> `m = n` by decide_tac >> gvs[]
QED

Theorem ae_rf_root_writer[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ SUC n < LENGTH bb.bb_instructions /\
  ae_avail fn bb (SUC n) op /\ ae_op fn op = Var v /\
  MEM v (EL n bb.bb_instructions).inst_outputs ==>
  op = Var v
Proof
  Cases_on `op` >> simp[subst_op_map_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  `n < SUC n` by simp[] >> drule_all ae_copy_root_order >> rpt strip_tac >> `F` by decide_tac
QED

Theorem ae_rf_kept_output[local]:
  ssa_form fn /\ MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  ~ae_deleted fn i /\ MEM v i.inst_outputs ==> ae_op fn (Var v) = Var v
Proof
  strip_tac >> simp[subst_op_map_def] >>
  Cases_on `FLOOKUP (assign_elim_copies fn) v` >> simp[] >>
  `v IN FDOM (assign_elim_copy fn)` by fs[FLOOKUP_DEF] >>
  fs[assign_elim_copy_domain,ae_deleted_def] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  metis_tac[ssa_form_output_unique,MEM,fn_insts_mem_block]
QED

Theorem ae_rf_step_map[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  SUC n < LENGTH bb.bb_instructions /\ ae_avail fn bb (SUC n) op /\
  step_back_assign (EL n bb.bb_instructions) op = SOME a ==>
  (if ae_deleted fn (EL n bb.bb_instructions) then ae_op fn op = ae_op fn a
   else step_back_assign (ae_inst fn (EL n bb.bb_instructions)) (ae_op fn op) =
        SOME (ae_op fn a))
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  `MEM (EL n bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  `!v. ae_op fn op = Var v /\ MEM v i.inst_outputs ==> op = Var v` by
    (rpt strip_tac >> irule ae_rf_root_writer >> metis_tac[]) >>
  Cases_on `ae_deleted fn i`
  >- (simp[] >> `i.inst_opcode = ASSIGN /\ ?x src. i.inst_outputs = [x] /\ i.inst_operands = [src]` by
        metis_tac[ae_deleted_def,assign_elim_forwardable_shape] >>
      `FLOOKUP (assign_elim_copies fn) x = SOME (ae_op fn src)` by metis_tac[ae_copy_root] >>
      namedCases_on `op` ["c","v","lbl"] >> gvs[step_back_assign_def,subst_op_map_def] >>
      Cases_on `v = x` >> gvs[subst_op_map_def]) >>
  simp[] >>
  `!v. MEM v i.inst_outputs ==> ae_op fn (Var v) = Var v` by metis_tac[ae_rf_kept_output] >>
  Cases_on `op` >> gvs[step_back_assign_def,subst_op_map_def,subst_operands_map_def] >>
  rename1 `Var v` >>
  Cases_on `MEM v i.inst_outputs` >> fs[]
  >- (gvs[AllCaseEqs()] >> Cases_on `i.inst_operands` >> fs[subst_operands_map_def]) >>
  Cases_on `FLOOKUP (assign_elim_copies fn) v` >> gvs[step_back_assign_def,subst_op_map_def] >>
  Cases_on `x` >> gvs[step_back_assign_def] >> `~MEM s i.inst_outputs` by metis_tac[] >> simp[]
QED

Theorem ae_rf_same_after[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label ==>
  !n op1 op2. n < LENGTH bb.bb_instructions /\
    ae_avail fn bb n op1 /\ ae_avail fn bb n op2 /\
    same_after_assigns (REVERSE (TAKE n bb.bb_instructions)) op1 op2 ==>
    same_after_assigns (REVERSE (ae_image fn (TAKE n bb.bb_instructions)))
      (ae_op fn op1) (ae_op fn op2)
Proof
  strip_tac >> Induct >- simp[same_after_assigns_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  `TAKE (SUC n) bb.bb_instructions = TAKE n bb.bb_instructions ++ [EL n bb.bb_instructions]` by
    simp[TAKE_EL_SNOC,ADD1,SNOC_APPEND] >>
  Cases_on `ae_op fn op1 = ae_op fn op2` >- simp[] >>
  `op1 <> op2` by metis_tac[] >>
  qpat_x_assum `same_after_assigns _ op1 op2` mp_tac >>
  simp[REVERSE_APPEND,same_after_assigns_def] >>
  namedCases_on `step_back_assign (EL n bb.bb_instructions) op1` ["","a"] >> simp[] >>
  namedCases_on `step_back_assign (EL n bb.bb_instructions) op2` ["","b"] >> simp[] >> strip_tac >>
  `ae_avail fn bb n a /\ ae_avail fn bb n b` by
    (mp_tac (Q.INST [`op` |-> `op1`,`a` |-> `a`] ae_rf_available_back) >>
     mp_tac (Q.INST [`op` |-> `op2`,`a` |-> `b`] ae_rf_available_back) >> simp[]) >>
  `same_after_assigns (REVERSE (ae_image fn (TAKE n bb.bb_instructions))) (ae_op fn a) (ae_op fn b)` by
    metis_tac[] >>
  Cases_on `ae_deleted fn (EL n bb.bb_instructions)` >>
  mp_tac (Q.INST [`op` |-> `op1`,`a` |-> `a`] ae_rf_step_map) >>
  mp_tac (Q.INST [`op` |-> `op2`,`a` |-> `b`] ae_rf_step_map) >>
  simp[FILTER_APPEND,MAP_APPEND,REVERSE_APPEND,same_after_assigns_def] >>
  metis_tac[]
QED

Theorem ae_rf_resolve_step[local]:
  inst_wf i /\ i.inst_opcode = ASSIGN ==>
  ?a. step_back_assign i op = SOME a /\
      !xs. resolve_block_assigns (i::xs) op = resolve_block_assigns xs a
Proof
  strip_tac >> Cases_on `op` >> simp[step_back_assign_def,resolve_block_assigns_def] >>
  rename1 `Var v` >> Cases_on `MEM v i.inst_outputs` >> simp[] >>
  fs[inst_wf_def,LENGTH_EQ_NUM_compute] >> gvs[]
QED

Theorem ae_rf_resolve[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label ==>
  !n l op. l <= n /\ n < LENGTH bb.bb_instructions /\ ae_avail fn bb n op /\
    EVERY (\i. i.inst_opcode = ASSIGN) (DROP l (TAKE n bb.bb_instructions)) ==>
    ae_avail fn bb l (resolve_block_assigns (REVERSE (DROP l (TAKE n bb.bb_instructions))) op) /\
    resolve_block_assigns (REVERSE (ae_image fn (DROP l (TAKE n bb.bb_instructions)))) (ae_op fn op) =
      ae_op fn (resolve_block_assigns (REVERSE (DROP l (TAKE n bb.bb_instructions))) op)
Proof
  strip_tac >> Induct >- simp[resolve_block_assigns_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `l = SUC n` >- simp[resolve_block_assigns_def,DROP_TAKE] >>
  `l <= n /\ n < LENGTH bb.bb_instructions` by decide_tac >>
  `DROP l (TAKE (SUC n) bb.bb_instructions) = DROP l (TAKE n bb.bb_instructions) ++ [EL n bb.bb_instructions]` by
    (`TAKE (SUC n) bb.bb_instructions = SNOC (EL n bb.bb_instructions) (TAKE n bb.bb_instructions)` by simp[TAKE_EL_SNOC,ADD1] >>
     simp[DROP_APPEND1,LENGTH_TAKE,SNOC_APPEND]) >>
  `EVERY (\i. i.inst_opcode = ASSIGN) (DROP l (TAKE n bb.bb_instructions)) /\
   (EL n bb.bb_instructions).inst_opcode = ASSIGN` by fs[EVERY_APPEND] >>
  `inst_wf (EL n bb.bb_instructions)` by
    (fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  drule_all (Q.INST [`i` |-> `EL n bb.bb_instructions`] ae_rf_resolve_step) >>
  disch_then (strip_assume_tac o Q.SPEC `op`) >>
  `ae_avail fn bb n a` by metis_tac[ae_rf_available_back] >>
  first_x_assum (qspecl_then [`l`,`a`] mp_tac) >> simp[] >> strip_tac >>
  simp[FILTER_APPEND,MAP_APPEND,REVERSE_APPEND] >>
  Cases_on `ae_deleted fn (EL n bb.bb_instructions)` >> simp[]
  >- (mp_tac (Q.INST [`op` |-> `op`,`a` |-> `a`] ae_rf_step_map) >> simp[]) >>
  `inst_wf (ae_inst fn (EL n bb.bb_instructions)) /\
   (ae_inst fn (EL n bb.bb_instructions)).inst_opcode = ASSIGN` by
    (qpat_x_assum `inst_wf (EL n bb.bb_instructions)` mp_tac >> simp[inst_wf_def,subst_operands_map_def]) >>
  mp_tac (Q.INST [`op` |-> `ae_op fn op`,`i` |-> `ae_inst fn (EL n bb.bb_instructions)`] ae_rf_resolve_step) >> simp[] >> strip_tac >>
  `step_back_assign (ae_inst fn (EL n bb.bb_instructions)) (ae_op fn op) = SOME (ae_op fn a)` by
    (mp_tac (Q.INST [`op` |-> `op`,`a` |-> `a`] ae_rf_step_map) >> simp[]) >>
  gvs[]
QED

Theorem ae_rf_pair[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  bb'.bb_instructions = ae_image fn bb.bb_instructions /\ revert_forward_pair bb i j ==>
  revert_forward_pair bb'
    (LENGTH (ae_image fn (TAKE i bb.bb_instructions)))
    (LENGTH (ae_image fn (TAKE j bb.bb_instructions)))
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  drule revert_forward_pair_split >> strip_tac >>
  `i < j /\ j < LENGTH bb.bb_instructions /\
    EL i bb.bb_instructions = a /\ EL j bb.bb_instructions = b /\
    TAKE i bb.bb_instructions = pre /\
    TAKE j bb.bb_instructions = pre ++ a::mid /\
    DROP (SUC i) (TAKE j bb.bb_instructions) = mid` by
    (simp[EL_APPEND,TAKE_APPEND,TAKE_LENGTH_TOO_LONG,DROP_APPEND] >>
     `LENGTH pre + SUC (LENGTH mid) - LENGTH pre = SUC (LENGTH mid)` by decide_tac >>
     simp[TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG]) >>
  `~ae_deleted fn a /\ ~ae_deleted fn b` by simp[ae_deleted_def,is_forwardable_assign_def] >>
  `bb'.bb_instructions = ae_image fn pre ++ ae_inst fn a :: ae_image fn mid ++ ae_inst fn b :: ae_image fn post` by
    simp[FILTER_APPEND,MAP_APPEND] >>
  `ae_avail fn bb i p /\ ae_avail fn bb i src /\ ae_avail fn bb i rds /\
    ae_avail fn bb j p' /\ ae_avail fn bb j rds'` by
    (`i < LENGTH bb.bb_instructions` by decide_tac >>
     mp_tac (Q.INST [`op` |-> `p`,`n` |-> `i`] ae_rf_operand_available) >>
     mp_tac (Q.INST [`op` |-> `rds`,`n` |-> `i`] ae_rf_operand_available) >>
     mp_tac (Q.INST [`op` |-> `src`,`n` |-> `i`] ae_rf_operand_available) >>
     mp_tac (Q.INST [`op` |-> `p'`,`n` |-> `j`] ae_rf_operand_available) >>
     mp_tac (Q.INST [`op` |-> `rds'`,`n` |-> `j`] ae_rf_operand_available) >> simp[]) >>
  `ae_avail fn bb (SUC i) (resolve_block_assigns (REVERSE mid) p') /\
   ae_avail fn bb (SUC i) (resolve_block_assigns (REVERSE mid) rds') /\
   resolve_block_assigns (REVERSE (ae_image fn mid)) (ae_op fn p') = ae_op fn (resolve_block_assigns (REVERSE mid) p') /\
   resolve_block_assigns (REVERSE (ae_image fn mid)) (ae_op fn rds') = ae_op fn (resolve_block_assigns (REVERSE mid) rds')` by
    (mp_tac ae_rf_resolve >> impl_tac >- simp[] >>
     disch_then (fn th => mp_tac (Q.SPECL [`j`,`SUC i`,`p'`] th) >> mp_tac (Q.SPECL [`j`,`SUC i`,`rds'`] th)) >>
     `SUC i <= j` by decide_tac >> simp[]) >>
  `a.inst_outputs = []` by
    (`inst_wf a` by (qpat_x_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >> disch_then (qspecl_then [`bb`,`a`] mp_tac) >> simp[]) >>
     qpat_x_assum `inst_wf a` mp_tac >> simp[inst_wf_def]) >>
  `ae_avail fn bb i (resolve_block_assigns (REVERSE mid) p') /\
   ae_avail fn bb i (resolve_block_assigns (REVERSE mid) rds')` by
    (`SUC i < LENGTH bb.bb_instructions` by decide_tac >>
     rpt conj_tac >>
     mp_tac (Q.INST [`n` |-> `i`,`op` |-> `resolve_block_assigns (REVERSE mid) p'`,
       `a` |-> `resolve_block_assigns (REVERSE mid) p'`] ae_rf_available_back) >>
     mp_tac (Q.INST [`n` |-> `i`,`op` |-> `resolve_block_assigns (REVERSE mid) rds'`,
       `a` |-> `resolve_block_assigns (REVERSE mid) rds'`] ae_rf_available_back) >>
     simp[step_back_assign_def] >> Cases_on `resolve_block_assigns (REVERSE mid) p'` >>
     Cases_on `resolve_block_assigns (REVERSE mid) rds'` >> simp[]) >>
  `same_after_assigns (REVERSE (ae_image fn pre)) (ae_op fn src) (Lit 0w) /\
   same_after_assigns (REVERSE (ae_image fn pre)) (ae_op fn p) (ae_op fn (resolve_block_assigns (REVERSE mid) p')) /\
   same_after_assigns (REVERSE (ae_image fn pre)) (ae_op fn rds) (ae_op fn (resolve_block_assigns (REVERSE mid) rds'))` by
    (mp_tac ae_rf_same_after >> impl_tac >- simp[] >>
     disch_then (fn th =>
       mp_tac (Q.SPECL [`i`,`src`,`Lit 0w`] th) >>
       mp_tac (Q.SPECL [`i`,`p`,`resolve_block_assigns (REVERSE mid) p'`] th) >>
       mp_tac (Q.SPECL [`i`,`rds`,`resolve_block_assigns (REVERSE mid) rds'`] th)) >>
     simp[subst_op_map_def]) >>
  `LENGTH (ae_image fn (TAKE j bb.bb_instructions)) = LENGTH (ae_image fn pre) + SUC (LENGTH (ae_image fn mid))` by
    simp[FILTER_APPEND,MAP_APPEND] >>
  mp_tac (Q.INST [`bb` |-> `bb'`,`pre` |-> `ae_image fn pre`,`mid` |-> `ae_image fn mid`,
    `a` |-> `ae_inst fn a`,`b` |-> `ae_inst fn b`,`post` |-> `ae_image fn post`,
    `p` |-> `ae_op fn p`,`p'` |-> `ae_op fn p'`,`rds` |-> `ae_op fn rds`,
    `rds'` |-> `ae_op fn rds'`,`src` |-> `ae_op fn src`] revert_forward_pair_segment) >>
  impl_tac >- (simp[subst_operands_map_def,EVERY_MAP,EVERY_MEM,MEM_FILTER] >> qpat_x_assum `EVERY _ mid` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> metis_tac[]) >>
  simp[]
QED

Theorem ae_revert_forward_at:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  bb'.bb_instructions = ae_image fn bb.bb_instructions /\ revert_forward_at bb k ==>
  revert_forward_at bb' (LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions)))
Proof
  simp[revert_forward_at_def] >> rpt strip_tac >>
  metis_tac[ae_rf_pair,LENGTH_MAP]
QED
