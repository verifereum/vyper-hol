Theory o2RemoveUnusedKeepDecode
Ancestors
  o2RemoveUnusedKeepOrder o2RemoveUnusedKeepShape o2RunKeepBoundary
  o2Keep2Step o2AssignElimStop decodeStopReach
  readWindowTransport decodeAbortDefs decodeAbortProps decodeWindowStutter
  removeUnusedCorrectnessProofs removeUnusedProofs removeUnusedDefs
  venomInst venomExecSemantics venomState venomInstProofs venomWf venomWfProps
  venomExecProps venomFnInstsProofs stateEquiv stateEquivProofs stateFrame
  irSupply unitShapeDefs passSharedDefs passSharedProps makeSsaOrderDecodeWindow
  list rich_list finite_map pred_set relation arithmetic
  lowerDloadSafetyAmbient o1FrameLockstep ptrDiscipline o1PassContract o2PtrRow
  ptrSafeRun unitShapeDefs o1ContractSimplifyCfgSrcFrame o2PtrRunDriver
  contextCodegenRel o2PassContract o2UnitShapeDefs venomExecProofs venomInstProps

Theorem ru_kept_operands[local]:
  MEM i (fn_insts fn') /\ MEM (Var v) i.inst_operands ==>
  MEM v (fn_ir_vars fn')
Proof
  simp[fn_ir_vars_member] >>
  metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]
QED

Theorem ru_pure_filter[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  !xs s t. (!i. MEM i xs ==> MEM i (fn_insts fn)) /\
    execution_equiv (COMPL (set (fn_ir_vars fn'))) s t /\ pure_decode_run xs s ==>
    pure_decode_run (FILTER (\i. MEM i (fn_insts fn')) xs) t
Proof
  strip_tac >> qpat_x_assum `fn' = _` (ASSUME_TAC o SYM) >>
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `decode_fault_at h s \/ _` DISJ_CASES_TAC
  >- (`h.inst_opcode = ASSERT` by fs[decode_fault_at_def] >>
      `MEM h (fn_insts fn')` by
        (irule (cj 2 ru_function_inst_members) >> simp[] >> qexistsl_tac [`fn`,`remove_unused_keep_alloca_op`] >>
         fs[is_removable_def,is_volatile_def] >> metis_tac[]) >>
      `!op. MEM op h.inst_operands ==> eval_operand op t = eval_operand op s` by
        (rpt strip_tac >> Cases_on `op` >>
         fs[eval_operand_def,execution_equiv_def,execution_frame_def] >>
         metis_tac[ru_kept_operands]) >>
      simp_tac std_ss [FILTER,COND_CLAUSES,Once pure_decode_run_def] >>
      asm_rewrite_tac[Once pure_decode_run_def] >> disj1_tac >> metis_tac[decode_fault_at_def,MEM]) >>
  pop_assum (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `u` strip_assume_tac)) >>
  Cases_on `MEM h (fn_insts fn')`
  >- (`?v. step_inst_base h t = OK v /\
          execution_equiv (COMPL (set (fn_ir_vars fn'))) u v` by
        (irule read_window_step_execution_equiv >>
         simp[] >> metis_tac[ru_kept_operands]) >>
      simp[Once pure_decode_run_def] >> DISJ2_TAC >>
      first_x_assum irule >> simp[] >>
      qexists_tac `u with vs_inst_idx := SUC s.vs_inst_idx` >>
      fs[execution_equiv_def,execution_frame_def,lookup_var_def]) >>
  `is_effect_free_op h.inst_opcode` by
    (mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`,`i` |-> `h`] ru_deleted_opcode) >>
     impl_tac >- (simp[remove_unused_keep_alloca_op_def,remove_unused_must_preserve_op_def] >> metis_tac[]) >>
     metis_tac[read_window_opcode_facts,MEM]) >>
  `state_equiv (set h.inst_outputs) s u` by
    metis_tac[step_inst_base_effect_free_state_equiv] >>
  `!v. MEM v h.inst_outputs ==> ~MEM v (fn_ir_vars fn')` by metis_tac[ru_deleted_outputs] >>
  simp[] >> first_x_assum irule >> simp[] >>
  qexists_tac `u with vs_inst_idx := SUC s.vs_inst_idx` >>
  fs[state_equiv_def,execution_equiv_def,execution_frame_def,lookup_var_def] >>
  metis_tac[]
QED

val pos = ``\n. LENGTH (FILTER P (TAKE n (xs:instruction list)))``;
val ready = ``\n. n < LENGTH (xs:instruction list) /\ P (EL n xs)``;

Theorem ru_filter_no_write[local]:
  ~writes_between xs v a b ==>
  ~writes_between (FILTER P xs) v (^pos a) (^pos b)
Proof
  strip_tac >> mp_tac (Q.INST [`pre` |-> `[]:instruction list`,
    `keep` |-> `P`,`lo` |-> `a`,`hi` |-> `b`,`xs` |-> `xs`,
    `ys` |-> `FILTER P xs`,`pos` |-> `^pos`,`v` |-> `v`]
    make_ssa_filter_no_write) >> simp[]
QED

Theorem ru_filter_dda[local]:
  (!i d v. ^ready i /\ d < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands /\
    MEM v (EL d xs).inst_outputs ==> P (EL d xs)) /\
  pure_dda_step xs i d /\ ^ready i ==>
  pure_dda_step (FILTER P xs) (^pos i) (^pos d) /\ ^ready d
Proof
  strip_tac >> fs[pure_dda_step_def] >>
  `d < LENGTH xs /\ P (EL d xs)` by metis_tac[LESS_TRANS] >>
  `^pos d < ^pos i /\ ^pos i < LENGTH (FILTER P xs)` by
    simp[make_ssa_filter_count_strict,filter_take_lt] >>
  simp[filter_take_el,make_ssa_filter_count_strict,filter_take_lt] >> qexists_tac `v` >> simp[filter_take_el] >>
  mp_tac (Q.INST [`a` |-> `SUC d`,`b` |-> `i`] ru_filter_no_write) >>
  simp[filter_take_keep]
QED

Theorem ru_filter_anchor[local]:
  (!i d v. ^ready i /\ d < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands /\
    MEM v (EL d xs).inst_outputs ==> P (EL d xs)) /\
  (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = ASSERT ==> P (EL i xs)) ==>
  !src k p v. anchored_before src k p v ==> src = xs /\ ^ready k /\ ^ready p /\
    (!d. d < LENGTH xs /\ MEM v (EL d xs).inst_outputs ==> P (EL d xs)) ==>
    anchored_before (FILTER P xs) (^pos k) (^pos p) v
Proof
  strip_tac >>
  `!i d. pure_dda_step xs i d /\ ^ready i ==>
    pure_dda_step (FILTER P xs) (^pos i) (^pos d) /\ ^ready d` by
    metis_tac[ru_filter_dda] >>
  `!j u. RTC (pure_dda_step xs) j u ==> ^ready j ==>
      RTC (pure_dda_step (FILTER P xs)) (^pos j) (^pos u) /\ ^ready u` by
    (mp_tac (Q.INST [`ys` |-> `FILTER P xs`,`pos` |-> `^pos`,`ready` |-> `^ready`,`xs` |-> `xs`]
       map_pure_dda_path) >> simp[] >> metis_tac[]) >>
  ho_match_mp_tac anchored_before_ind >> conj_tac >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `src = xs` SUBST_ALL_TAC
  >- (`^ready j` by metis_tac[LESS_EQ_LESS_TRANS] >>
      `RTC (pure_dda_step (FILTER P xs)) (^pos j) (^pos u) /\ ^ready u` by metis_tac[] >>
      RULE_ASSUM_TAC BETA_RULE >>
      irule (cj 1 anchored_before_rules) >>
      qexistsl_tac [`^pos j`,`^pos u`] >>
      simp[filter_take_el,make_ssa_filter_count_mono] >>
      `MIN (^pos u) (^pos p) = ^pos (MIN u p) /\
        MAX (^pos u) (^pos p) = ^pos (MAX u p)` by
        (Cases_on `u = p` >- simp[MIN_DEF,MAX_DEF] >>
         Cases_on `u < p`
         >- (`^pos u < ^pos p` by simp[make_ssa_filter_count_strict] >>
             fs[MIN_DEF,MAX_DEF]) >>
         `p < u` by decide_tac >>
         `^pos p < ^pos u` by simp[make_ssa_filter_count_strict] >>
         fs[MIN_DEF,MAX_DEF] >> simp[]) >>
      RULE_ASSUM_TAC BETA_RULE >>
      `^pos j = ^pos k \/ (EL j xs).inst_opcode = ASSERT` by
        (Cases_on `j = k` >> fs[]) >>
      RULE_ASSUM_TAC BETA_RULE >> asm_rewrite_tac[] >>
      mp_tac (Q.INST [`a` |-> `MIN u p`,`b` |-> `MAX u p`,`P` |-> `P`] ru_filter_no_write) >>
      simp[]) >>
  rename1 `pure_decode_opcode (EL d xs).inst_opcode` >>
  `d < LENGTH xs /\ d < k /\ d < p` by (fs[MIN_DEF,AllCaseEqs()] >> decide_tac) >>
  `^ready d` by metis_tac[] >>
  `^pos d < ^pos k /\ ^pos d < ^pos p` by simp[make_ssa_filter_count_strict] >>
  RULE_ASSUM_TAC BETA_RULE >>
  `~writes_between (FILTER P xs) v (SUC (^pos d)) (^pos p)` by
    (mp_tac (Q.INST [`a` |-> `SUC d`,`b` |-> `p`,`P` |-> `P`] ru_filter_no_write) >>
     simp[filter_take_keep]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  irule (cj 2 anchored_before_rules) >>
  qexists_tac `^pos d` >> simp[filter_take_el,MIN_DEF,AllCaseEqs()] >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem ru_filter_window[local]:
  (!i d v. ^ready i /\ d < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands /\
    MEM v (EL d xs).inst_outputs ==> P (EL d xs)) /\
  (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = ASSERT ==> P (EL i xs)) /\
  read_window_anchored xs k m /\ P (EL k xs) ==>
  read_window_anchored (FILTER P xs) (^pos k) (^pos m)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `read_window_anchored xs k m` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `k < LENGTH xs /\ P (EL m xs)` by metis_tac[LESS_TRANS] >>
  `^pos k < ^pos m /\ ^pos m < LENGTH (FILTER P xs)` by simp[make_ssa_filter_count_strict,filter_take_lt] >>
  RULE_ASSUM_TAC BETA_RULE >>
  simp[read_window_anchored_def,filter_take_el] >>
  conj_tac >- fs[] >>
  rpt gen_tac >> strip_tac >>
  `p < LENGTH (FILTER P xs)` by decide_tac >>
  qpat_assum `p < LENGTH (FILTER P xs)` (strip_assume_tac o MATCH_MP make_ssa_filter_index_back) >>
  rename1 `LENGTH (FILTER P (TAKE q xs)) = p` >>
  `k < q /\ q <= m` by
    (conj_tac
     >- (CCONTR_TAC >> `q <= k` by decide_tac >>
         `^pos q <= ^pos k` by (BETA_TAC >> irule make_ssa_filter_count_mono >> simp[]) >> fs[] >> decide_tac) >>
     CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
     `^pos m < ^pos q` by (BETA_TAC >> irule make_ssa_filter_count_strict >> simp[]) >> fs[] >> decide_tac) >>
  qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `q` (fn th =>
    qpat_assum `k < q` (fn a => qpat_assum `q <= m` (fn b =>
      map_every ASSUME_TAC (CONJUNCTS (MATCH_MP th (CONJ a b))))))) >>
  `EL p (FILTER P xs) = EL q xs` by metis_tac[filter_take_el] >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `!d. d < LENGTH xs /\ MEM v (EL d xs).inst_outputs ==> P (EL d xs)` by metis_tac[] >>
  qpat_x_assum `!v. MEM (Var v) (EL q xs).inst_operands ==> _` (qspec_then `v` (fn th =>
    qpat_assum `MEM (Var v) (EL q xs).inst_operands` (strip_assume_tac o MATCH_MP th)))
  >- (disj1_tac >> qexists_tac `^pos i` >>
      `i < LENGTH xs /\ P (EL i xs)` by metis_tac[LESS_TRANS] >>
      `^pos i < ^pos q` by (BETA_TAC >> irule make_ssa_filter_count_strict >> simp[]) >>
      RULE_ASSUM_TAC BETA_RULE >>
      simp[filter_take_el,make_ssa_filter_count_mono,make_ssa_filter_count_strict]) >>
  disj2_tac >>
  mp_tac (BETA_RULE (Q.INST [`xs` |-> `xs`,`P` |-> `P`] ru_filter_anchor)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`xs`,`k`,`q`,`v`] mp_tac) >> simp[]
QED

Theorem ru_window_anchored[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  read_window_anchored bb.bb_instructions k m /\ MEM (EL k bb.bb_instructions) (fn_insts fn') ==>
  read_window_anchored (FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE k bb.bb_instructions)))
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE m bb.bb_instructions)))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |-> `\i. MEM i (fn_insts fn')`] ru_filter_window)) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >>
      `MEM (EL d bb.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts,EL_MEM] >>
      metis_tac[ru_function_operand_defs]) >>
  rpt strip_tac >>
  irule (cj 2 ru_function_inst_members) >> simp[] >>
  qexistsl_tac [`fn`,`remove_unused_keep_alloca_op`] >>
  simp[is_removable_def,is_volatile_def] >> metis_tac[MEM_fn_insts,EL_MEM]
QED

Theorem ru_filter_slice[local]:
  a <= b /\ b <= LENGTH xs ==>
  TAKE (^pos b - ^pos a) (DROP (^pos a) (FILTER P xs)) =
    FILTER P (TAKE (b-a) (DROP a xs))
Proof
  strip_tac >>
  `TAKE b xs = TAKE a xs ++ TAKE (b-a) (DROP a xs)` by
    metis_tac[take_drop_partition] >>
  `FILTER P (TAKE b xs) = FILTER P (TAKE a xs) ++
      FILTER P (TAKE (b-a) (DROP a xs))` by metis_tac[FILTER_APPEND_DISTRIB] >>
  `FILTER P xs = FILTER P (TAKE a xs) ++
      FILTER P (TAKE (b-a) (DROP a xs)) ++ FILTER P (DROP b xs)` by
    metis_tac[FILTER_APPEND_DISTRIB,TAKE_DROP,APPEND_ASSOC] >>
  `^pos b - ^pos a = LENGTH (FILTER P (TAKE (b-a) (DROP a xs)))` by simp[] >>
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `FILTER P xs = _ ++ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  BETA_TAC >> PURE_ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  PURE_REWRITE_TAC [DROP_LENGTH_APPEND] >>
  qpat_assum `LENGTH (FILTER P (TAKE b xs)) - _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [TAKE_LENGTH_APPEND] >> REFL_TAC
QED

Theorem ru_filter_drop[local]:
  DROP (^pos k) (FILTER P xs) = FILTER P (DROP k xs)
Proof
  `FILTER P xs = FILTER P (TAKE k xs) ++ FILTER P (DROP k xs)` by
    metis_tac[TAKE_DROP,FILTER_APPEND_DISTRIB] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[DROP_LENGTH_APPEND]
QED

Theorem ru_window_mem_slice[local]:
  (!i. MEM i xs ==> MEM i (fn_insts fn)) ==>
  !i. MEM i (TAKE n (DROP k xs)) ==> MEM i (fn_insts fn)
Proof
  metis_tac[MEM_TAKE,MEM_DROP_IMP]
QED

Theorem ru_filter_suffix_start[local]:
  p <= k /\ k < LENGTH xs /\
  (!d. p <= d /\ d < k ==> ~P (EL d xs)) ==>
  DROP (^pos k) (FILTER P xs) = FILTER P (DROP p xs)
Proof
  strip_tac >>
  `FILTER P (TAKE (k-p) (DROP p xs)) = []` by
    (simp[FILTER_EQ_NIL,EVERY_MEM,MEM_EL,EL_TAKE,EL_DROP] >>
     rpt strip_tac >> fs[LENGTH_TAKE_EQ,LENGTH_DROP,MIN_DEF,AllCaseEqs()] >>
     `p <= p+n /\ p+n < k /\ n+p < LENGTH xs /\ n < k-p` by decide_tac >>
     fs[EL_TAKE,EL_DROP] >> qpat_x_assum `!d. p <= d /\ d < k ==> _` (qspec_then `n+p` mp_tac) >> simp[] >> metis_tac[]) >>
  `DROP p xs = TAKE (k-p) (DROP p xs) ++ DROP k xs` by
    (`k-p+p = k` by decide_tac >> metis_tac[TAKE_DROP,DROP_DROP_T]) >>
  PURE_REWRITE_TAC [ru_filter_drop] >>
  qpat_assum `DROP p xs = _ ++ _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[FILTER_APPEND_DISTRIB]
QED

Theorem ru_pure_head[local]:
  pure_decode_run (DROP j ys) t /\ j < LENGTH ys ==>
  ~MEM (EL j ys).inst_opcode [MLOAD; ILOAD; SHA3]
Proof
  strip_tac >> qpat_x_assum `pure_decode_run _ _` mp_tac >>
  simp[Once DROP_CONS_EL,Once pure_decode_run_def,decode_fault_at_def,
    pure_decode_opcode_def,operand_only_opcode_def] >> Cases_on `(EL j ys).inst_opcode` >> simp[]
QED

val keep = ``\i. MEM i (fn_insts fn')``;
val hyp_prefix = ``\xs p (u:venom_state).
  if p < LENGTH xs /\ MEM (EL p xs).inst_opcode [MLOAD; ILOAD; SHA3]
  then ?m u' out. read_window_anchored xs p m /\
             step_inst_base (EL p xs) u = OK u' /\
             (EL p xs).inst_outputs = [out] /\
             !w. pure_decode_run (TAKE (m-p) (DROP (SUC p) xs))
                   (update_var out w u' with vs_inst_idx := SUC u.vs_inst_idx)
  else pure_decode_run (DROP p xs) u``;

Theorem ru_hyp_prefix[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  xs = bb.bb_instructions /\ ys = FILTER ^keep xs /\
  p <= k /\ k < LENGTH xs /\ ^keep (EL k xs) /\
  j = LENGTH (FILTER ^keep (TAKE k xs)) /\
  (!d. p <= d /\ d < k ==> ~(^keep (EL d xs))) /\
  execution_equiv (COMPL (set (fn_ir_vars fn'))) u v /\
  ^hyp_prefix xs p u ==> ^hyp_prefix ys j v
Proof
  BETA_TAC >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `fn' = _` (ASSUME_TAC o SYM) >>
  `p < LENGTH xs /\ j < LENGTH ys` by
    (conj_tac >- decide_tac >>
     qpat_assum `j = _` SUBST1_TAC >>
     qpat_assum `ys = _` SUBST1_TAC >>
     irule filter_take_lt >> simp[]) >>
  `!i. MEM i xs ==> MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `DROP j ys = FILTER ^keep (DROP p xs)` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `^keep`] ru_filter_suffix_start)) >> simp[]) >>
  Cases_on `MEM (EL p xs).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- suspend "read" >>
  `pure_decode_run (DROP p xs) u` by fs[] >>
  `pure_decode_run (DROP j ys) v` by
    (qpat_assum `DROP j ys = _` SUBST1_TAC >>
     irule ru_pure_filter >> simp[] >>
     metis_tac[MEM_DROP_IMP]) >>
  `~MEM (EL j ys).inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[ru_pure_head] >>
  asm_rewrite_tac[]
QED

Resume ru_hyp_prefix[read]:
  qpat_x_assum `if _ then _ else _` mp_tac >>
  qpat_assum `p < LENGTH xs` (fn a =>
    qpat_assum `MEM (EL p xs).inst_opcode [MLOAD; ILOAD; SHA3]` (fn b =>
      simp_tac bool_ss [a,b])) >>
  disch_then (qx_choose_then `m` (qx_choose_then `u'` (qx_choose_then `out`
    (map_every ASSUME_TAC o CONJUNCTS)))) >>
  `p < m /\ m < LENGTH xs` by fs[read_window_anchored_def] >>
  Cases_on `p = k`
  >- suspend "kept_read" >>
  `p < k` by decide_tac >>
  `~MEM (EL p xs) (fn_insts fn')` by metis_tac[LESS_EQ_REFL] >>
  `MEM (EL p xs) (fn_insts fn)` by metis_tac[EL_MEM] >>
  `~MEM out (fn_ir_vars fn')` by metis_tac[ru_deleted_outputs,MEM] >>
  `?w. u' = update_var out w u` by metis_tac[decode_read_step_result] >>
  `execution_equiv (COMPL (set (fn_ir_vars fn')))
    (update_var out 0w u' with vs_inst_idx := SUC u.vs_inst_idx) v` by
    (fs[execution_equiv_def,execution_frame_def,lookup_var_def,update_var_def,FLOOKUP_UPDATE] >> rpt strip_tac >> IF_CASES_TAC >> fs[]) >>
  `pure_decode_run
    (FILTER ^keep (TAKE (m-p) (DROP (SUC p) xs))) v` by
    (irule ru_pure_filter >> conj_tac >- metis_tac[ru_window_mem_slice] >>
     qexists_tac `update_var out 0w u' with vs_inst_idx := SUC u.vs_inst_idx` >> simp[] >> metis_tac[]) >>
  `pure_decode_run (FILTER ^keep (DROP (SUC p) xs)) v` by
    (metis_tac[pure_decode_run_append,FILTER_APPEND_DISTRIB,TAKE_DROP]) >>
  `DROP p xs = EL p xs :: DROP (SUC p) xs` by metis_tac[DROP_CONS_EL] >>
  `DROP j ys = FILTER ^keep (DROP (SUC p) xs)` by
    (qpat_assum `DROP j ys = _` SUBST1_TAC >>
     qpat_assum `DROP p xs = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
  `pure_decode_run (DROP j ys) v` by metis_tac[] >>
  `~MEM (EL j ys).inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[ru_pure_head] >>
  qpat_assum `~MEM (EL j ys).inst_opcode [MLOAD; ILOAD; SHA3]`
    (fn th => simp_tac bool_ss [th]) >>
  first_assum ACCEPT_TAC
QED

Resume ru_hyp_prefix[kept_read]:
  `MEM (EL p xs) (fn_insts fn')` by metis_tac[] >>
  `EL j ys = EL p xs` by
    (qpat_assum `j = _` SUBST1_TAC >>
     qpat_assum `ys = _` SUBST1_TAC >>
     qpat_assum `p = k` SUBST1_TAC >>
     irule filter_take_el >> simp[]) >>
  `MEM (EL j ys).inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  qpat_assum `j < LENGTH ys` (fn a =>
    qpat_assum `MEM (EL j ys).inst_opcode [MLOAD; ILOAD; SHA3]` (fn b =>
      simp_tac bool_ss [a,b])) >>
  `?v'. step_inst_base (EL p xs) v = OK v' /\
     execution_equiv (COMPL (set (fn_ir_vars fn'))) u' v'` by
    (mp_tac (Q.INST [`inst` |-> `EL p xs`,`s` |-> `u`,`t` |-> `v`,`s'` |-> `u'`,
       `mask` |-> `COMPL (set (fn_ir_vars fn'))`] read_window_step_execution_equiv) >>
     impl_tac >- (rpt conj_tac >> simp_tac (srw_ss()) [] >> metis_tac[ru_kept_operands,MEM]) >>
     disch_then ACCEPT_TAC) >>
  qabbrev_tac `m' = LENGTH (FILTER ^keep (TAKE m xs))` >>
  `read_window_anchored ys j m'` by
    (qpat_assum `ys = _` SUBST1_TAC >>
     qpat_assum `j = _` SUBST1_TAC >>
     simp_tac (srw_ss()) [Abbr`m'`] >>
     mp_tac (Q.INST [`k` |-> `p`,`m` |-> `m`] ru_window_anchored) >> simp[] >> metis_tac[]) >>
  `MEM (EL m xs) (fn_insts fn')` by
    (irule (cj 2 ru_function_inst_members) >>
     fs[read_window_anchored_def,is_removable_def,is_volatile_def] >>
     qexistsl_tac [`fn`,`remove_unused_keep_alloca_op`] >>
     simp[] >> metis_tac[EL_MEM]) >>
  `TAKE (m'-j) (DROP (SUC j) ys) =
    FILTER ^keep (TAKE (m-p) (DROP (SUC p) xs))` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `^keep`,`a` |-> `SUC p`,`b` |-> `SUC m`] ru_filter_slice)) >>
     impl_tac >- decide_tac >>
     `LENGTH (FILTER ^keep (TAKE (SUC p) xs)) = SUC (LENGTH (FILTER ^keep (TAKE p xs))) /\
       LENGTH (FILTER ^keep (TAKE (SUC m) xs)) = SUC (LENGTH (FILTER ^keep (TAKE m xs)))` by
       (BETA_TAC >> conj_tac >> irule filter_take_keep >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
     RULE_ASSUM_TAC BETA_RULE >>
     `LENGTH (FILTER ^keep (TAKE (SUC p) xs)) = SUC j /\
       LENGTH (FILTER ^keep (TAKE (SUC m) xs)) = SUC m'` by
       (fs[Abbr`m'`]) >>
     qpat_assum `ys = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `LENGTH (FILTER ^keep (TAKE (SUC p) xs)) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `LENGTH (FILTER ^keep (TAKE (SUC m) xs)) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) []) >>
  qexistsl_tac [`m'`,`v'`,`out`] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- metis_tac[] >- metis_tac[] >>
  qx_gen_tac `w` >>
  `execution_equiv (COMPL (set (fn_ir_vars fn')))
     (update_var out w u' with vs_inst_idx := SUC u.vs_inst_idx)
     (update_var out w v' with vs_inst_idx := SUC v.vs_inst_idx)` by
    (fs[execution_equiv_def,execution_frame_def,lookup_var_def,update_var_def,FLOOKUP_UPDATE] >> rpt strip_tac >> IF_CASES_TAC >> fs[]) >>
  qpat_assum `TAKE (m'-j) _ = _` SUBST1_TAC >>
  irule ru_pure_filter >> conj_tac >- metis_tac[ru_window_mem_slice] >>
  qexists_tac `update_var out w u' with vs_inst_idx := SUC u.vs_inst_idx` >> simp[] 
QED
Finalise ru_hyp_prefix


Theorem ru_stop_transfer_state[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
  keep_paired (EL k bb.bb_instructions) j /\
  (!d. s.vs_inst_idx <= d /\ d < k ==> ~MEM (EL d bb.bb_instructions) (fn_insts fn')) /\
  active_inst fn' j t /\ keep2_state_agrees fn fn' s t /\
  keep2_ghosts fn fn' G tn G' tn' /\ decode_stop G tn fn s ==>
  decode_stop G' tn' fn' t
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `fn' = _` (ASSUME_TAC o SYM) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `ALL_DISTINCT (fn_labels fn')` by metis_tac[ru_function_labels,wf_function_def] >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = j` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_state_lookup] >>
  `bb'.bb_instructions = FILTER ^keep bb.bb_instructions /\
    EL k bb.bb_instructions = EL t.vs_inst_idx bb'.bb_instructions /\
    t.vs_inst_idx = LENGTH (FILTER ^keep (TAKE k bb.bb_instructions))` by
    (mp_tac (Q.INST [`j` |-> `t.vs_inst_idx`,`l` |-> `s.vs_current_bb`] ru_kept_position) >>
     impl_tac >- (fs[keep_paired_def] >> metis_tac[]) >>
     simp_tac (srw_ss()) []) >>
  `MEM (EL k bb.bb_instructions) (fn_insts fn')` by
    metis_tac[lookup_block_MEM,EL_MEM,MEM_fn_insts] >>
  `!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)` by
    (simp[fn_ir_vars_member] >> metis_tac[ru_function_inst_members,MEM_fn_insts,fn_insts_mem_block]) >>
  qabbrev_tac `matched = \v. if MEM v (fn_ir_vars fn') then SOME (Var v) else NONE` >>
  `FINITE {v | IS_SOME (matched v)}` by simp[Abbr`matched`] >>
  `!v op. matched v = SOME op ==>
    lookup_var v s = eval_operand op t /\
    op_prov G (Var v) = op_prov G' op /\ op_taint tn (Var v) = op_taint tn' op /\
    (!w. op = Var w /\ retpc_var fn' w ==> retpc_var fn v)` by
    (rpt gen_tac >> simp[Abbr`matched`,AllCaseEqs()] >> strip_tac >>
     qpat_x_assum `Var v = op` (SUBST_ALL_TAC o SYM) >>
     fs[eval_operand_def,keep2_state_lookup,keep2_ghosts_def,op_prov_def,op_taint_def,var_taint_def] >>
     metis_tac[ru_retpc_var_back]) >>
  `s.vs_labels = t.vs_labels /\ s.vs_call_ctx = t.vs_call_ctx /\
    s.vs_returndata = t.vs_returndata /\ s.vs_code = t.vs_code /\
    s.vs_data_section = t.vs_data_section` by
    (qpat_assum `keep2_state_agrees fn fn' s t` (strip_assume_tac o REWRITE_RULE [keep2_state_agrees_def]) >>
     qpat_assum `execution_frame _ = execution_frame _`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [execution_frame_def] o Q.AP_TERM
         `\x. (x.vs_labels,x.vs_call_ctx,x.vs_returndata,x.vs_code,x.vs_data_section)`)) >>
  `decode_prefix_reloc_ok G tn fn s` by fs[decode_stop_def] >>
  `decode_prefix_reloc_ok G' tn' fn' t` suffices_by
    (strip_tac >> PURE_REWRITE_TAC [decode_stop_def] >> rpt conj_tac
     >- (simp[in_decode_abort_prefix_def] >> metis_tac[decode_prefix_reloc_ok_abort_prefix])
     >- first_assum ACCEPT_TAC >>
     rpt strip_tac >> irule MEM_lookup_block >> fs[fn_labels_def]) >>
  PURE_REWRITE_TAC [decode_prefix_reloc_ok_def] >>
  qexists_tac `bb'` >> asm_rewrite_tac[] >>
  map_every qx_gen_tac [`move_site`,`target_hyp`] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  mp_tac (Q.INST [`matched` |-> `matched`, `G` |-> `G`, `G'` |-> `G'`,
    `fn` |-> `fn`, `fn'` |-> `fn'`, `tn` |-> `tn`, `tn'` |-> `tn'`,
    `s` |-> `s`, `t` |-> `t`, `u` |-> `target_hyp`,
    `move_site` |-> `move_site`] ae_stop_relocate_source) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `reloc` (qx_choose_then `vars` (map_every ASSUME_TAC o CONJUNCTS))) >>
  qabbrev_tac `source_hyp = target_hyp with vs_vars := vars` >>
  `execution_equiv (COMPL (set (fn_ir_vars fn'))) source_hyp target_hyp` by
    (simp[execution_equiv_def,execution_frame_def,Abbr`source_hyp`,lookup_var_def] >>
     rpt strip_tac >>
     qpat_assum `!v op. _ ==> FLOOKUP vars v = _`
       (qspecl_then [`v`,`Var v`] (mp_tac o BETA_RULE)) >>
     simp_tac (srw_ss()) [eval_operand_def,lookup_var_def] >>
     metis_tac[]) >>
  qpat_x_assum `decode_prefix_reloc_ok G tn fn s`
    (strip_assume_tac o PURE_REWRITE_RULE [decode_prefix_reloc_ok_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME source_bb` >>
  `source_bb = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `!reloc t'. _` (qspecl_then [`reloc`,`source_hyp`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (rpt strip_tac >> simp[Abbr`source_hyp`,lookup_var_def] >> first_x_assum drule >> simp[])
      >- (rpt strip_tac >> simp[Abbr`source_hyp`,lookup_var_def] >> first_x_assum drule >> simp[]) >>
      simp[Abbr`source_hyp`] >> metis_tac[]) >>
  qpat_x_assum `source_bb = bb` SUBST_ALL_TAC >>
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`u` |-> `source_hyp`,`v` |-> `target_hyp`,
    `xs` |-> `bb.bb_instructions`,`ys` |-> `bb'.bb_instructions`,
    `p` |-> `s.vs_inst_idx`,`j` |-> `t.vs_inst_idx`] ru_hyp_prefix)) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `t.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC [th]) >>
  `LENGTH (FILTER ^keep (TAKE k bb.bb_instructions)) < LENGTH (FILTER ^keep bb.bb_instructions) /\
    EL (LENGTH (FILTER ^keep (TAKE k bb.bb_instructions))) (FILTER ^keep bb.bb_instructions) = j` by
    (BETA_TAC >> conj_tac >- (irule filter_take_lt >> simp[]) >>
     metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  asm_rewrite_tac[]
QED


Theorem ru_stop_transfer_shape:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s) vs C keep_paired
    (keep_deleted Ck) (keep2_frames_agree Ck keep_paired)
Proof
  strip_tac >> PURE_REWRITE_TAC [stop_transfer_prefix_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `frame_reachable vs C stk PG G tn fn i s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\
   keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn'` by
    fs[keep2_frames_agree_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    (qpat_assum `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` mp_tac >>
     qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[lookup_function_ru_context]) >>
  `!d. s.vs_inst_idx <= d /\ d < k ==> ~MEM (EL d bb.bb_instructions) (fn_insts fn')` by
    fs[keep_deleted_def] >>
  metis_tac[ru_stop_transfer_state]
QED

Theorem ru_kept_decode_read:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  t.vs_inst_idx < LENGTH bb'.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx bb'.bb_instructions = i /\
  keep2_state_agrees fn fn' s t /\ decode_read_at fn i s ==>
  decode_read_at fn' i t
Proof
  strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_state_agrees_def] >>
  `bb'.bb_instructions = FILTER ^keep bb.bb_instructions /\
    t.vs_inst_idx = LENGTH (FILTER ^keep (TAKE s.vs_inst_idx bb.bb_instructions))` by
    (mp_tac (Q.INST [`j` |-> `t.vs_inst_idx`,`k` |-> `s.vs_inst_idx`,`l` |-> `s.vs_current_bb`] ru_kept_position) >>
     impl_tac >- metis_tac[] >> strip_tac >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  `MEM bb fn.fn_blocks /\ MEM i (fn_insts fn')` by
    metis_tac[lookup_block_MEM,MEM_fn_insts,EL_MEM] >>
  qabbrev_tac `u = s with vs_gas_readings := t.vs_gas_readings` >>
  `decode_read_at fn i u` by simp[Abbr`u`,decode_read_at_gas_readings] >>
  `!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)` by
    (simp[fn_ir_vars_member] >> metis_tac[ru_function_inst_members,MEM_fn_insts,fn_insts_mem_block]) >>
  `execution_equiv (COMPL (set (fn_ir_vars fn'))) u t` by
    (fs[execution_equiv_def,keep2_state_lookup,Abbr`u`,execution_frame_def,lookup_var_def] >> metis_tac[]) >>
  `u.vs_inst_idx = s.vs_inst_idx /\ u.vs_current_bb = s.vs_current_bb` by simp[Abbr`u`] >>
  `decode_abort_prefix_at bb u /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by
    (fs[decode_read_at_def] >> metis_tac[optionTheory.SOME_11]) >>
  `^hyp_prefix bb'.bb_instructions t.vs_inst_idx t` by
    (mp_tac (BETA_RULE (Q.INST [`p` |-> `s.vs_inst_idx`,`k` |-> `s.vs_inst_idx`,
      `j` |-> `t.vs_inst_idx`,`xs` |-> `bb.bb_instructions`,`ys` |-> `bb'.bb_instructions`,
      `v` |-> `t`] ru_hyp_prefix)) >>
     impl_tac >- (asm_rewrite_tac[] >> fs[decode_abort_prefix_at_def,Abbr`u`] >> metis_tac[]) >>
     BETA_TAC >> disch_then ACCEPT_TAC) >>
  `decode_abort_prefix_at bb' t` by
    (PURE_REWRITE_TAC [decode_abort_prefix_at_def] >> RULE_ASSUM_TAC BETA_RULE >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [decode_read_at_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `bb'` >> simp_tac bool_ss [get_instruction_def] >> metis_tac[]
QED
