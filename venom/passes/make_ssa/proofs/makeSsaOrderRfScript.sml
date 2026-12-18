Theory makeSsaOrderRf
Ancestors
  makeSsaOrder makeSsaOrderBasic makeSsaOrderCtx makeSsaOrderCuts makeSsaRfWitness
  lowerDloadConfiguredOrigins contextCodegenRel dftGasToListReachBoundary
  dftWf simplifyCfgStruct makeSsaDefs makeSsaCurrentProps passSimulationProps
  venomWf venomInst venomExecProofs list rich_list sorting arithmetic

Triviality back_nonassign:
  i.inst_opcode <> ASSIGN /\ step_back_assign i a = SOME b ==> b = a
Proof
  Cases_on `a` >> simp[step_back_assign_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality same_after_assigns_filter:
  !xs a b. EVERY (\i. i.inst_opcode = ASSIGN ==> keep i) xs /\
    same_after_assigns xs a b ==>
    same_after_assigns (FILTER keep xs) a b
Proof
  Induct >> simp[same_after_assigns_def] >> rpt gen_tac >>
  Cases_on `a = b` >> simp[] >>
  Cases_on `step_back_assign h a` >>
  Cases_on `step_back_assign h b` >> simp[] >> strip_tac >>
  Cases_on `keep h`
  >- (simp[same_after_assigns_def] >> metis_tac[]) >>
  `h.inst_opcode <> ASSIGN` by metis_tac[] >>
  metis_tac[back_nonassign]
QED

Triviality ordered_rf_segment:
  bb_well_formed bb /\ bb.bb_instructions = pre ++ a::mid ++ b::post /\
  a.inst_opcode = RETURNDATACOPY /\ b.inst_opcode = REVERT /\
  EVERY (\i. i.inst_opcode = ASSIGN) mid ==>
  (make_ssa_order_block bb).bb_instructions =
    (FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++
     FILTER (\i. ~is_pseudo i.inst_opcode) pre) ++ a::mid ++ [b]
Proof
  strip_tac >>
  `LENGTH pre + SUC (LENGTH mid) = PRE (LENGTH bb.bb_instructions)` by
    (qpat_assum `bb_well_formed bb`
       (qspec_then `LENGTH pre + SUC (LENGTH mid)` mp_tac o
        cj 3 o PURE_REWRITE_RULE [bb_well_formed_def]) >>
     simp[EL_APPEND, is_terminator_def]) >>
  `post = []` by
    (Cases_on `post` >> simp[] >>
     qpat_x_assum `_ = PRE (LENGTH bb.bb_instructions)` mp_tac >>
     simp[] >> decide_tac) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (pre ++ a::mid)` by
    (drule bb_well_formed_front_nonterminators >>
     simp[FRONT_APPEND] >> metis_tac[]) >>
  `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) pre =
    FILTER (\i. ~is_pseudo i.inst_opcode) pre` by
    (simp[FILTER_EQ] >> fs[EVERY_MEM]) >>
  `FILTER (\i. is_terminator i.inst_opcode) pre = [] /\
    FILTER (\i. is_terminator i.inst_opcode) mid = [] /\
    FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) mid = mid` by
    fs[FILTER_EQ_NIL, FILTER_EQ_ID, EVERY_MEM, is_pseudo_def] >>
  simp_tac std_ss [make_ssa_order_block_def, basic_block_accfupds] >>
  simp[FILTER_APPEND_DISTRIB, is_pseudo_def, is_terminator_def]
QED

Triviality ordered_revert_prefix_length:
  bb_well_formed bb /\ bb.bb_instructions = pre ++ a::mid ++ b::post /\
  b.inst_opcode = REVERT /\
  (make_ssa_order_block bb).bb_instructions = prefix ++ a::mid ++ [b] ==>
  LENGTH prefix = LENGTH pre
Proof
  strip_tac >>
  `LENGTH pre + SUC (LENGTH mid) = PRE (LENGTH bb.bb_instructions)` by
    (qpat_assum `bb_well_formed bb`
       (qspec_then `LENGTH pre + SUC (LENGTH mid)` mp_tac o
        cj 3 o PURE_REWRITE_RULE [bb_well_formed_def]) >>
     simp[EL_APPEND, is_terminator_def]) >>
  mp_tac (Q.INST [`bb` |-> `bb`] make_ssa_order_block_insts_perm) >>
  disch_then (assume_tac o MATCH_MP PERM_LENGTH) >>
  qpat_x_assum `LENGTH pre + SUC (LENGTH mid) = PRE _` mp_tac >>
  qpat_assum `(make_ssa_order_block bb).bb_instructions = _`
    (rewrite_tac o single) >>
  simp[] >> decide_tac
QED

Triviality get_instruction_unique:
  ALL_DISTINCT bb.bb_instructions /\
  get_instruction bb j = SOME i /\ get_instruction bb k = SOME i ==> j = k
Proof
  fs[get_instruction_def, AllCaseEqs()] >> metis_tac[ALL_DISTINCT_EL_IMP]
QED

Theorem make_ssa_order_revert_forward_at:
  bb_well_formed bb /\ revert_forward_at bb k ==>
  revert_forward_at (make_ssa_order_block bb) k
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_at _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_at_def]) >>
  drule revert_forward_pair_split >> strip_tac >>
  qabbrev_tac `prefix = FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++
    FILTER (\i. ~is_pseudo i.inst_opcode) pre` >>
  `(make_ssa_order_block bb).bb_instructions = prefix ++ a::mid ++ [b]` by
    metis_tac[ordered_rf_segment] >>
  `!x y. same_after_assigns (REVERSE pre) x y ==>
      same_after_assigns (REVERSE prefix) x y` by
    (simp[Abbr `prefix`, REVERSE_APPEND, GSYM FILTER_REVERSE] >>
     rpt strip_tac >> irule rf_same_after_assigns_append >>
     irule same_after_assigns_filter >> simp[EVERY_MEM, is_pseudo_def]) >>
  `revert_forward_pair (make_ssa_order_block bb) (LENGTH prefix)
     (LENGTH prefix + SUC (LENGTH mid))` by
    (irule revert_forward_pair_segment >> simp[] >>
     qexistsl [`a`, `b`, `p`, `p'`, `[]`, `rds`, `rds'`, `src`] >>
     simp[] >> metis_tac[]) >>
  `LENGTH prefix = LENGTH pre` by metis_tac[ordered_revert_prefix_length] >>
  simp[revert_forward_at_def] >> metis_tac[]
QED

Theorem make_ssa_order_revert_forward:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  in_revert_forward fn s ==> in_revert_forward (ordered_fn fn) t
Proof
  strip_tac >> drule make_ssa_order_cut_control >> strip_tac >>
  fs[in_revert_forward_def] >>
  `bb_well_formed bb /\ ALL_DISTINCT (fn_labels fn) /\
    ALL_DISTINCT (make_ssa_order_block bb).bb_instructions` by
    (`MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `ALL_DISTINCT bb.bb_instructions` by
       metis_tac[wf_fn_block_inst_ids_distinct, ALL_DISTINCT_MAP] >>
     fs[wf_function_def] >>
     metis_tac[make_ssa_order_block_insts_perm, ALL_DISTINCT_PERM]) >>
  `lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb) /\
    ALL_DISTINCT (fn_labels (ordered_fn fn))` by
    (conj_tac >- simp[lookup_block_map, make_ssa_order_block_label] >>
     PURE_REWRITE_TAC [fn_labels_def] >>
     simp[MAP_MAP_o, combinTheory.o_DEF, make_ssa_order_block_label] >>
     first_assum (ACCEPT_TAC o REWRITE_RULE [fn_labels_def])) >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
    get_instruction (make_ssa_order_block bb) t.vs_inst_idx = SOME i` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  qexists_tac `make_ssa_order_block bb` >>
  simp[lookup_block_map, make_ssa_order_block_label] >>
  `revert_forward_at (make_ssa_order_block bb) s.vs_inst_idx` by
    metis_tac[make_ssa_order_revert_forward_at] >>
  qpat_x_assum `revert_forward_at bb _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_at_def]) >>
  drule revert_forward_pair_split >> strip_tac >>
  qabbrev_tac `prefix = FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++
    FILTER (\i. ~is_pseudo i.inst_opcode) pre` >>
  `(make_ssa_order_block bb).bb_instructions = prefix ++ a::mid ++ [b]` by
    metis_tac[ordered_rf_segment] >>
  `LENGTH prefix = LENGTH pre` by metis_tac[ordered_revert_prefix_length] >>
  `get_instruction (make_ssa_order_block bb) (LENGTH prefix) = SOME a /\
    get_instruction (make_ssa_order_block bb) (LENGTH prefix + SUC (LENGTH mid)) = SOME b` by
    simp[get_instruction_def, EL_APPEND] >>
  `get_instruction bb (LENGTH pre) = SOME a /\
    get_instruction bb (LENGTH pre + SUC (LENGTH mid)) = SOME b` by
    simp[get_instruction_def, EL_APPEND] >>
  `t.vs_inst_idx = s.vs_inst_idx` by
    (fs[] >> metis_tac[get_instruction_unique, optionTheory.SOME_11]) >>
  gvs[]
QED
