(* Supply alignment of finite unchanged suffix segments. *)
Theory o1LowerDloadForwardAbort
Ancestors

  o1SafeUpto o1LowerDloadJointAssign o1LowerDloadAvailableSuffix o1ContractLowerDload lowerDloadDefs
  contextCodegenRel venomExecSemantics venomExecProps o1LowerDloadJointRelation o1LowerDloadExceptional
  o1LowerDloadJointScalar o1LowerDloadJointRangeCopy o1PassContract unitShapeDefs venomWf
  o1LowerDloadOccurrence o1LowerDloadEnvironment venomInst list gasEvents
  concretizePtrObservationInterface ptrDiscipline pointerConfinedDefs o1LowerDloadPtrDiscipline o1LowerDloadGhost
  finite_map

Theorem ld_supply_insts_unchanged_segment:
  !segment u.
  EVERY (\i. ~MEM i.inst_opcode [DLOAD; DLOADBYTES]) segment ==>
  lower_dload_insts_supply u segment = (segment,u)
Proof
  Induct >> simp[lower_dload_insts_supply_def] >> rpt strip_tac >>
  `lower_dload_inst_supply u h = ([h],u)` by
    (irule lower_dload_inst_supply_special >> simp[]) >> simp[]
QED

Theorem ld_supply_insts_segment:
  ins = prefix ++ segment ++ tail /\
  EVERY (\i. ~MEM i.inst_opcode [DLOAD; DLOADBYTES]) segment /\
  lower_dload_insts_supply u prefix = (expanded,v) /\
  lower_dload_insts_supply u ins = (outs,w) ==>
  ?tail'. outs = expanded ++ segment ++ tail'
Proof
  strip_tac >> drule ld_supply_insts_unchanged_segment >>
  disch_then (qspec_then `v` assume_tac) >>
  Cases_on `lower_dload_insts_supply v tail` >>
  `lower_dload_insts_supply v (segment ++ tail) = (segment ++ q,r)` by
    (irule ld_supply_insts_append >> metis_tac[]) >>
  `lower_dload_insts_supply u (prefix ++ (segment ++ tail)) =
     (expanded ++ (segment ++ q),r)` by
    (irule ld_supply_insts_append >> metis_tac[]) >>
  gvs[APPEND_ASSOC]
QED

Theorem ld_supply_segment_fetch:
  ins = prefix ++ segment ++ tail /\
  EVERY (\i. ~MEM i.inst_opcode [DLOAD; DLOADBYTES]) segment /\
  lower_dload_insts_supply u prefix = (expanded,v) /\
  lower_dload_insts_supply u ins = (outs,w) /\
  bb.bb_instructions = ins /\ bb'.bb_instructions = outs /\
  k < LENGTH segment ==>
  get_instruction bb (LENGTH prefix + k) =
  get_instruction bb' (LENGTH expanded + k)
Proof
  strip_tac >> drule_all ld_supply_insts_segment >> strip_tac >>
  gvs[get_instruction_def, LENGTH_APPEND, EL_APPEND_EQN]
QED

Theorem ld_supply_interval_fetch:
  lower_dload_insts_supply u bb.bb_instructions = (outs,w) /\
  lower_dload_insts_supply u (TAKE p bb.bb_instructions) = (expanded,v) /\
  bb'.bb_instructions = outs /\ p + n <= LENGTH bb.bb_instructions /\
  (!k inst. k < n /\ get_instruction bb (p+k) = SOME inst ==>
      ~MEM inst.inst_opcode [DLOAD; DLOADBYTES]) ==>
  !k. k < n ==> get_instruction bb (p+k) =
               get_instruction bb' (LENGTH expanded+k)
Proof
  strip_tac >>
  qabbrev_tac `segment = TAKE n (DROP p bb.bb_instructions)` >>
  `bb.bb_instructions = TAKE p bb.bb_instructions ++ segment ++
                         DROP n (DROP p bb.bb_instructions)` by
    (simp[Abbr `segment`] >> metis_tac[TAKE_DROP, APPEND_ASSOC]) >>
  `LENGTH segment = n` by simp[Abbr `segment`, LENGTH_TAKE, LENGTH_DROP] >>
  `EVERY (\i. ~MEM i.inst_opcode [DLOAD; DLOADBYTES]) segment` by
    (rewrite_tac[EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
     qpat_x_assum `MEM i segment` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `n' < n` by gvs[] >>
     gvs[Abbr `segment`, EL_TAKE, EL_DROP] >>
     qpat_x_assum `!k inst. _` (qspec_then `n'` mp_tac) >>
     simp[get_instruction_def]) >>
  rpt strip_tac >>
  `LENGTH (TAKE p bb.bb_instructions) = p` by simp[LENGTH_TAKE] >>
  drule ld_supply_segment_fetch >> simp[] >> metis_tac[]
QED

Theorem ld_forward_interval_unchanged:
  revert_forward_pair bb p j ==>
  SUC j <= LENGTH bb.bb_instructions /\
  (!k inst. k < SUC j - p /\ get_instruction bb (p+k) = SOME inst ==>
      ~MEM inst.inst_opcode [DLOAD; DLOADBYTES])
Proof
  simp[revert_forward_pair_def] >> strip_tac >>
  conj_tac
  >- gvs[get_instruction_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `k = 0` >- gvs[] >>
  Cases_on `p+k = j` >- gvs[] >>
  `p < p+k /\ p+k < j` by decide_tac >>
  `inst.inst_opcode = ASSIGN` by
    metis_tac[arithmeticTheory.ADD_COMM] >> simp[]
QED

Theorem ld_joint_control_forward_fetch:
  ld_joint_control u fn fn' s t /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j ==>
  ?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    !k. k <= j - s.vs_inst_idx ==>
      get_instruction bb (s.vs_inst_idx+k) =
      get_instruction bb' (t.vs_inst_idx+k)
Proof
  pure_rewrite_tac[ld_joint_control_def] >> strip_tac >>
  rename1 `lower_dload_block_supply u1 b = (b',u2)` >>
  `MEM b fn.fn_blocks` by (simp[MEM_EL] >> metis_tac[]) >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` by
    (irule MEM_lookup_block >> simp[]) >>
  `bb = b` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb = b` SUBST_ALL_TAC >>
  `MEM b' fn'.fn_blocks` by (simp[MEM_EL] >> metis_tac[]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME b'` by
    (irule MEM_lookup_block >> simp[] >>
     qpat_assum `lower_dload_block_supply _ _ = _` mp_tac >>
     simp[NoAsms, lower_dload_block_supply_def, AllCaseEqs()] >>
     strip_tac >>
     qpat_x_assum `_ with bb_instructions := _ = _` (SUBST1_TAC o SYM) >>
     simp[]) >>
  qexists_tac `b'` >> simp[] >>
  qpat_x_assum `lower_dload_block_supply _ _ = _` mp_tac >>
  simp[lower_dload_block_supply_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule ld_forward_interval_unchanged >> strip_tac >>
  drule ld_supply_interval_fetch >>
  disch_then (qspecl_then [`u3`, `s.vs_inst_idx`, `SUC j - s.vs_inst_idx`]
    mp_tac) >>
  `s.vs_inst_idx < j` by metis_tac[revert_forward_pair_def] >>
  `s.vs_inst_idx + (SUC j - s.vs_inst_idx) <=
    LENGTH (EL k fn.fn_blocks).bb_instructions` by decide_tac >>
  `!r. r <= j - s.vs_inst_idx ==> r < SUC j - s.vs_inst_idx` by decide_tac >>
  `(EL k fn'.fn_blocks).bb_instructions = insts` by
    (qpat_assum `_ with bb_instructions := _ = _` (SUBST1_TAC o SYM) >>
     simp[NoAsms]) >>
  disch_then (qspecl_then [`expanded`, `EL k fn'.fn_blocks`] mp_tac) >>
  fs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

(* The aligned forward interval is COPY, assignments, then REVERT. *)
Theorem ld_forward_interval_events:
  revert_forward_pair bb p j /\
  (!k. k <= j - p ==> get_instruction bb (p+k) =
                          get_instruction bb' (t.vs_inst_idx+k)) ==>
  gas_events_block fuel C owner bb' t = []
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair _ _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  rename1 `copy_inst.inst_opcode = RETURNDATACOPY` >>
  rename1 `revert_inst.inst_opcode = REVERT` >>
  `get_instruction bb' t.vs_inst_idx = SOME copy_inst` by
    metis_tac[arithmeticTheory.ADD_CLAUSES, arithmeticTheory.ZERO_LESS_EQ] >>
  simp[Once gas_events_block_def, gas_events_step_def, is_terminator_def] >>
  Cases_on `step_inst fuel C copy_inst t` >> simp[] >>
  irule ld_assign_suffix_events >>
  qexistsl_tac [`j - SUC p`, `revert_inst`] >> simp[] >>
  reverse conj_tac
  >- (`p + SUC (j - SUC p) = j /\ SUC (j - SUC p) <= j-p /\
       t.vs_inst_idx + SUC (j - SUC p) = j + SUC t.vs_inst_idx - SUC p`
        by decide_tac >>
      qpat_x_assum `!k. k <= _ ==> _`
        (qspec_then `SUC (j - SUC p)` assume_tac) >> metis_tac[]) >>
  rpt strip_tac >>
  `SUC k <= j-p /\ p < p + SUC k /\ p + SUC k < j` by decide_tac >>
  `get_instruction bb (p + SUC k) = SOME ii` by
    (qpat_x_assum `!k. k <= _ ==> _` (qspec_then `SUC k` mp_tac) >>
     gvs[arithmeticTheory.ADD_CLAUSES]) >>
  metis_tac[]
QED

(* The COPY discards the memory relation; only the finite suffix is aligned. *)
Theorem ld_available_forward_abort:
  s.vs_labels = t.vs_labels /\
  (!v. v IN V ==> (IS_SOME (FLOOKUP s.vs_vars v) <=>
                   IS_SOME (FLOOKUP t.vs_vars v))) /\
  revert_forward_pair bb s.vs_inst_idx j /\
  (!k. k <= j - s.vs_inst_idx ==>
    get_instruction bb (s.vs_inst_idx+k) =
    get_instruction bb' (t.vs_inst_idx+k)) /\
  (!k ii v. k <= j - s.vs_inst_idx /\
    get_instruction bb (s.vs_inst_idx+k) = SOME ii /\
    MEM (Var v) ii.inst_operands ==> v IN V) /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = RETURNDATACOPY /\
  inst.inst_operands = [dst;src;sz] /\
  eval_operand src s = eval_operand src t /\
  eval_operand sz s = eval_operand sz t /\
  s.vs_returndata = t.vs_returndata /\
  exec_block fuel C bb s = Abort reason s1 ==>
  ?t1. exec_block fuel C' bb' t = Abort reason t1
Proof
  strip_tac >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by
    (qpat_x_assum `!k. k <= _ ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  `IS_SOME (eval_operand dst s) <=> IS_SOME (eval_operand dst t)` by
    (irule ld_available_operand >> simp[] >> qexists_tac `V` >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!k ii v. _` (qspec_then `0` mp_tac) >>
     simp[] >> metis_tac[MEM]) >>
  qpat_x_assum `exec_block fuel C bb s = _` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs(), is_terminator_def] >> strip_tac >>
  (Cases_on `eval_operand dst t` >- gvs[] >>
   rename1 `eval_operand dst t = SOME target_dest` >>
   pure_once_rewrite_tac[exec_block_def] >> pure_asm_rewrite_tac[] >>
   simp[step_inst_non_invoke] >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
   simp[is_terminator_def] >>
   qpat_x_assum `write_memory_with_expansion _ _ s = s''` (SUBST_ALL_TAC o SYM) >>
   drule_at (Pat `exec_block _ _ _ _ = _`) ld_available_suffix_abort >>
   disch_then irule >>
   simp[venomStateTheory.write_memory_with_expansion_def,
        venomStateTheory.write_memory_def] >>
   qpat_x_assum `revert_forward_pair _ _ _`
     (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
   qexistsl_tac [`V`, `j - SUC s.vs_inst_idx`, `inst2`] >>
   simp[] >>
   (conj_tac
    >- (rpt strip_tac >>
        `SUC k <= j - s.vs_inst_idx` by decide_tac >>
        qpat_x_assum `!k ii v. _` (qspec_then `SUC k` mp_tac) >>
        simp[NoAsms, arithmeticTheory.ADD_CLAUSES] >>
        fs[arithmeticTheory.ADD_CLAUSES] >> metis_tac[]) >>
    conj_tac
    >- (rpt strip_tac >>
        `s.vs_inst_idx < k + SUC s.vs_inst_idx /\
         k + SUC s.vs_inst_idx < j` by decide_tac >> metis_tac[]) >>
    rpt strip_tac >>
    `SUC k <= j - s.vs_inst_idx` by decide_tac >>
    qpat_x_assum `!k. k <= _ ==> _` (qspec_then `SUC k` mp_tac) >>
    simp[arithmeticTheory.ADD_CLAUSES]))
QED

Theorem ld_joint_forward_abort:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline_upto lo ncut C vs /\ gas_cut ncut vs s /\ opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = Abort reason s1 ==>
  ?fn' bb' t1. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block fuel C' bb' t = Abort reason t1 /\
    gas_events_block fuel C fn.fn_name bb s = [] /\
    gas_events_block fuel C' fn'.fn_name bb' t = []
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by
    (drule ld_joint_source >> strip_tac >>
     drule occ_frame_reachable_annotation >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    (gvs[o1_ctx_shape_def, EVERY_MEM] >>
     first_x_assum drule >> simp[o1_fn_shape_def, wf_function_def, fn_labels_def]) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (qpat_assum `active_inst _ _ _` mp_tac >>
     simp[NoAsms, active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> simp[]) >>
     gvs[get_instruction_def]) >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (qpat_x_assum `in_revert_forward _ _`
       (strip_assume_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
     gvs[] >- metis_tac[] >>
     qpat_x_assum `revert_forward_pair _ _ _`
       (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >> gvs[]) >>
  `?dst src sz. inst.inst_operands = [dst;src;sz]` by
    metis_tac[revert_forward_pair_def, optionTheory.SOME_11] >>
  `eval_operand src s = eval_operand src t` by
    (drule ld_joint_copy_scalar_operand >> disch_then (drule_at (Pat `gas_cut _ _ _`)) >> disch_then irule >> simp[]) >>
  `eval_operand sz s = eval_operand sz t` by
    (drule ld_joint_copy_scalar_operand >> disch_then (drule_at (Pat `gas_cut _ _ _`)) >> disch_then irule >> simp[]) >>
  qhdtm_assum `ld_joint_boundary`
    (strip_assume_tac o REWRITE_RULE [ld_joint_boundary_def]) >>
  qhdtm_assum `ld_joint_frame`
    (strip_assume_tac o REWRITE_RULE [ld_joint_frame_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (qhdtm_assum `ld_joint_control`
       (strip_assume_tac o REWRITE_RULE [ld_joint_control_def]) >>
     drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  drule_all ld_joint_control_forward_fetch >> strip_tac >>
  `gas_events_block fuel C fn.fn_name bb s = []` by
    (irule ld_forward_interval_events >>
     goal_assum (drule_at Any) >> simp[]) >>
  `gas_events_block fuel C' fn'.fn_name bb' t = []` by
    (irule ld_forward_interval_events >>
     goal_assum (drule_at Any) >> simp[]) >>
  qexistsl_tac [`fn'`,`bb'`] >> simp[] >>
  irule ld_available_forward_abort >>
  qexistsl_tac [`C`, `{v | MEM v (fn_ir_vars fn)}`, `bb`, `dst`, `inst`,
                 `j`, `s`, `s1`, `src`, `sz`] >>
  simp[] >>
  conj_tac
  >- (rpt strip_tac >> drule ld_env_lookup_defined >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> irule ld_active_operand_ir_var >>
      qexistsl_tac [`ii`, `s with vs_inst_idx := s.vs_inst_idx + k`] >>
      simp[] >> simp[active_inst_def] >>
      `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
        metis_tac[lookup_block_MEM, lookup_block_label] >>
      qexists_tac `bb` >> gvs[get_instruction_def, AllCaseEqs()]) >>
  fs[ld_joint_local_fields_def]
QED

(* The discarded corridor needs only an environment and source annotations,
   not a target memory invariant, at its terminal instruction. *)
Theorem ld_forward_terminal_size:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  occurrence_annotation_ok fl n a U B HP H stk PG G s /\
  ptr_discipline lo C vs /\ opaque_use_ok fn /\ active_inst fn inst s /\
  ld_env_agree sites fn H tn s t /\ s.vs_labels = t.vs_labels /\
  inst.inst_opcode = REVERT /\ inst.inst_operands = [addr;sz] ==>
  eval_operand sz s = eval_operand sz t
Proof
  strip_tac >>
  `frame_reachable vs C stk PG G tn fn inst s` by
    metis_tac[occ_frame_reachable_projection] >>
  `taint_ok fn tn inst s` by metis_tac[ptr_discipline_def] >>
  `op_taint tn sz = {}` by metis_tac[ptr_terminal_length_taint] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    metis_tac[ptr_discipline_fn_ptr_ok] >>
  `MEM fn C.ctx_functions /\ FDOM G SUBSET fn_pv P fn` by
    metis_tac[frame_reachable_prov_support] >>
  `MEM inst (fn_insts fn)` by
    (fs[active_inst_def, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[MEM_EL]) >>
  `ptr_use_ok P (fn_pv P fn) inst` by
    (gvs[EVERY_MEM, fn_ptr_ok_def] >> metis_tac[]) >>
  `op_prov G sz = NONE` by metis_tac[ptr_terminal_length_prov] >>
  `occurrence_env_ok fl B (a::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `op_prov H sz = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `sz` mp_tac) >>
     simp[occurrence_param_ok_def]) >>
  irule ld_env_operand_clean >> simp[] >>
  qexistsl_tac [`H`,`fn`,`sites`,`tn`] >> simp[] >>
  conj_tac
  >- (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
      simp[] >> qexistsl_tac [`inst`,`s`] >>
      simp[unitShapeDefsTheory.retpc_use_ok_def]) >>
  metis_tac[ld_active_operand_ir_var, MEM]
QED

Theorem ld_forward_copy_environment:
  ld_env_agree sites fn H tn s t /\ s.vs_labels = t.vs_labels /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_outputs = [] /\
  step_inst fuel C inst s = OK s1 /\ step_inst fuel C' inst t = OK t1 ==>
  ld_env_agree sites fn (occurrence_step a HP H inst s1)
    (step_taint inst s s1 tn) s1 t1 /\ s1.vs_labels = t1.vs_labels
Proof
  strip_tac >>
  `s1.vs_vars = s.vs_vars /\ t1.vs_vars = t.vs_vars /\
   s1.vs_labels = s.vs_labels /\ t1.vs_labels = t.vs_labels` by
    (qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
     qpat_x_assum `step_inst fuel C' inst t = _` mp_tac >>
     simp[step_inst_non_invoke] >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
     simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     simp[venomStateTheory.write_memory_with_expansion_def,
          venomStateTheory.write_memory_def]) >>
  gvs[ld_env_agree_def, occurrence_step_def, set_prov_def,
      step_taint_def, set_var_taint_def, op_taint_def, FLOOKUP_DRESTRICT]
QED

Theorem ld_forward_assign_environment:
  ld_env_agree sites fn H tn s t /\ s.vs_labels = t.vs_labels /\
  active_inst fn inst s /\ inst.inst_opcode = ASSIGN /\
  step_inst fuel C inst s = OK s1 ==>
  ?t1. step_inst fuel C' inst t = OK t1 /\
    ld_env_agree sites fn (occurrence_step a HP H inst s1)
      (step_taint inst s s1 tn) s1 t1 /\ s1.vs_labels = t1.vs_labels
Proof
  strip_tac >>
  `?op out x. inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
     eval_operand op s = SOME x /\ s1 = update_var out x s` by
    metis_tac[ld_assign_success_iff] >>
  `MEM inst (fn_insts fn)` by
    (fs[active_inst_def, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[MEM_EL]) >>
  `!v. op = Var v ==> MEM v (fn_ir_vars fn)` by
    metis_tac[ld_active_operand_ir_var, MEM] >>
  `IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t)` by
    (irule ld_env_operand_defined >> metis_tac[]) >>
  Cases_on `eval_operand op t` >- gvs[] >>
  rename1 `eval_operand op t = SOME y` >>
  qexists_tac `update_var out y t` >>
  conj_tac >- (simp[ld_assign_success_iff] >> metis_tac[]) >>
  conj_tac >- (gvs[] >> irule ld_env_assign_update >> metis_tac[]) >>
  gvs[venomStateTheory.update_var_def]
QED

Theorem ld_available_suffix_revert_empty:
  !d s t bb bb' ri fuel C C' s1 vs stk PG G tn fn cur n a U B HP H sites lo fl.
  occ_frame_reachable vs C stk PG G tn fn cur s n a U B HP H /\
  occurrence_annotation_ok fl n a U B HP H stk PG G s /\
  ptr_discipline lo C vs /\ opaque_use_ok fn /\ active_inst fn cur s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME cur /\
  ld_env_agree sites fn H tn s t /\ s.vs_labels = t.vs_labels /\
  (!k. k <= d ==> get_instruction bb (s.vs_inst_idx + k) =
                  get_instruction bb' (t.vs_inst_idx + k)) /\
  get_instruction bb (s.vs_inst_idx + d) = SOME ri /\
  ri.inst_opcode = REVERT /\
  (!k ii. k < d /\ get_instruction bb (s.vs_inst_idx + k) = SOME ii ==>
          ii.inst_opcode = ASSIGN) /\
  exec_block fuel C bb s = Abort Revert_abort s1 /\ s1.vs_returndata = [] ==>
  ?t1. exec_block fuel C' bb' t = Abort Revert_abort t1 /\ t1.vs_returndata = []
Proof
  Induct_on `d`
  >- suspend "terminal"
  >> suspend "assign"
QED

Resume ld_available_suffix_revert_empty[terminal]:
  rpt gen_tac >> simp[] >> strip_tac >>
  `cur = ri` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `cur = ri` (SUBST_ALL_TAC o SYM) >>
  `get_instruction bb' t.vs_inst_idx = SOME cur` by metis_tac[] >>
  qpat_x_assum `get_instruction bb s.vs_inst_idx = get_instruction bb' t.vs_inst_idx` kall_tac >>
  qpat_x_assum `exec_block fuel C bb s = _` mp_tac >>
  simp[Once exec_block_def] >> simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  `eval_operand sz_op s = eval_operand sz_op t` by
    (irule ld_forward_terminal_size >> metis_tac[]) >>
  `IS_SOME (eval_operand off_op s) <=> IS_SOME (eval_operand off_op t)` by
    (irule ld_env_operand_defined >> simp[] >>
     qexistsl_tac [`H`,`fn`,`sites`,`tn`] >> simp[] >>
     metis_tac[ld_active_operand_ir_var, MEM]) >>
  Cases_on `eval_operand off_op t` >> gvs[] >>
  simp[Once exec_block_def] >> simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  gvs[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def]
QED

Resume ld_available_suffix_revert_empty[assign]:
  rpt gen_tac >> strip_tac >>
  `cur.inst_opcode = ASSIGN` by
    (qpat_x_assum `!k ii. k < SUC d /\ _ ==> _` (qspec_then `0` mp_tac) >>
     simp[NoAsms] >> metis_tac[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME cur` by
    (qpat_x_assum `!k. k <= SUC d ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  qpat_x_assum `exec_block fuel C bb s = _` mp_tac >>
  simp[Once exec_block_def, is_terminator_def, AllCaseEqs()] >> strip_tac
  >- (drule_all ld_forward_assign_environment >>
      disch_then (qspecl_then [`a`,`HP`,`C'`] strip_assume_tac) >>
      rename1 `step_inst fuel C' cur t = OK t2` >>
      `?out x. s'' = update_var out x s` by
        metis_tac[ld_assign_success_iff] >>
      `?out y. t2 = update_var out y t` by
        metis_tac[ld_assign_success_iff] >>
      Cases_on `get_instruction bb (SUC s.vs_inst_idx)`
      >- (qpat_x_assum `exec_block fuel C bb _ = _` mp_tac >>
          simp[Once exec_block_def, venomStateTheory.update_var_def]) >>
      rename1 `get_instruction bb (SUC s.vs_inst_idx) = SOME next` >>
      `active_inst fn next (s'' with vs_inst_idx := SUC s.vs_inst_idx)` by
        (simp[active_inst_def] >> qexists_tac `bb` >>
         gvs[venomStateTheory.update_var_def, get_instruction_def] >>
         metis_tac[lookup_block_MEM, lookup_block_label]) >>
      `occ_frame_reachable vs C stk PG (step_prov PG G cur s'')
         (step_taint cur s s'' tn) fn next
         (s'' with vs_inst_idx := SUC s.vs_inst_idx) n a U B HP
         (occurrence_step a HP H cur s'')` by
        (drule occ_frame_reachable_next >>
         simp[is_terminator_def, occurrence_sites_step_def] >>
         disch_then irule >> metis_tac[]) >>
      `occurrence_annotation_ok fl n a U B HP (occurrence_step a HP H cur s'')
         stk PG (step_prov PG G cur s'')
         (s'' with vs_inst_idx := SUC s.vs_inst_idx)` by
        (drule occurrence_annotation_next >>
         disch_then (qspecl_then [`s''`,`cur`,`SUC s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
         simp[occurrence_sites_step_def]) >>
      pure_once_rewrite_tac[exec_block_def] >> pure_asm_rewrite_tac[] >>
      simp[is_terminator_def] >>
      first_x_assum (drule_at (Pat `occ_frame_reachable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
      disch_then irule >>
      simp[] >>
      rpt conj_tac
      >- (qexistsl_tac [`ri`,`s1`] >>
          simp[arithmeticTheory.ADD_CLAUSES] >>
          conj_tac >- (rpt strip_tac >>
            qpat_x_assum `!k ii. k < SUC d /\ _ ==> _`
              (qspecl_then [`SUC k`,`ii`] mp_tac) >>
            simp[NoAsms, arithmeticTheory.ADD_CLAUSES] >> metis_tac[]) >>
          rpt strip_tac >>
          qpat_x_assum `!k. k <= SUC d ==> _` (qspec_then `SUC k` mp_tac) >>
          simp[arithmeticTheory.ADD_CLAUSES] >>
          gvs[venomStateTheory.update_var_def, arithmeticTheory.ADD_CLAUSES, NoAsms])
      >- metis_tac[]
      >- (qexists_tac `sites` >> gvs[ld_env_agree_def]) >>
      qexists_tac `fl` >> gvs[]) >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Finalise ld_available_suffix_revert_empty

Theorem ld_joint_forward_revert_empty:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline lo C vs /\ opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = Abort Revert_abort s1 /\ s1.vs_returndata = [] ==>
  ?fn' bb' t1. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block fuel C' bb' t = Abort Revert_abort t1 /\ t1.vs_returndata = []
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by
    (drule ld_joint_source >> strip_tac >>
     drule occ_frame_reachable_annotation >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    (gvs[o1_ctx_shape_def, EVERY_MEM] >>
     first_x_assum drule >> simp[o1_fn_shape_def, wf_function_def, fn_labels_def]) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (qpat_assum `active_inst _ _ _` mp_tac >>
     simp[NoAsms, active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> simp[]) >>
     gvs[get_instruction_def]) >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (qpat_x_assum `in_revert_forward _ _`
       (strip_assume_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
     gvs[] >- metis_tac[] >>
     qpat_x_assum `revert_forward_pair _ _ _`
       (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >> gvs[]) >>
  `?dst src sz. inst.inst_operands = [dst;src;sz]` by
    metis_tac[revert_forward_pair_def, optionTheory.SOME_11] >>
  `ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[ptr_discipline_upto_whole] >>
  `gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by
    simp[gas_cut_whole] >>
  `eval_operand src s = eval_operand src t` by
    (drule ld_joint_copy_scalar_operand >>
     disch_then (drule_at (Pat `gas_cut _ _ _`)) >>
     disch_then irule >> simp[]) >>
  `eval_operand sz s = eval_operand sz t` by
    (drule ld_joint_copy_scalar_operand >>
     disch_then (drule_at (Pat `gas_cut _ _ _`)) >>
     disch_then irule >> simp[]) >>
  drule ld_joint_source >> strip_tac >>
  qhdtm_assum `ld_joint_boundary`
    (strip_assume_tac o REWRITE_RULE [ld_joint_boundary_def]) >>
  qhdtm_assum `ld_joint_frame`
    (strip_assume_tac o REWRITE_RULE [ld_joint_frame_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (qhdtm_assum `ld_joint_control`
       (strip_assume_tac o REWRITE_RULE [ld_joint_control_def]) >>
     drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  drule_all ld_joint_control_forward_fetch >> strip_tac >>
  qexistsl_tac [`fn'`,`bb'`] >> simp[] >>
  `s.vs_labels = t.vs_labels` by gvs[ld_joint_local_fields_def] >>
  `ld_env_agree sites fn H tn s t` by
    gvs[ld_env_agree_def, op_taint_def] >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by
    (qpat_x_assum `!k. k <= _ ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  qpat_x_assum `exec_block fuel C bb s = _` mp_tac >>
  simp[Once exec_block_def, is_terminator_def, AllCaseEqs()] >> strip_tac
  >- suspend "copy_success"
  >> suspend "copy_abort"
QED

(* Exact forwarding payloads are reconstructed from the common copied bytes,
   not from a memory relation across the forwarding corridor. *)

Theorem ld_forward_back_prov[local]:
  step_back_assign i p = SOME old ==>
  op_prov (occurrence_step a HP H i s) p = op_prov H old
Proof
  Cases_on `p` >> simp[step_back_assign_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[op_prov_def, occurrence_step_def, o1FrameLockstepTheory.FLOOKUP_set_prov] >>
  Cases_on `i.inst_operands` >>
  gvs[occurrence_out_def, out_prov_def, first_prov_def, op_prov_def] >>
  Cases_on `h` >> simp[op_prov_def] >>
  rename1 `FLOOKUP H v` >> Cases_on `FLOOKUP H v` >> simp[]
QED

Theorem ld_forward_prefix_alias_facts[local]:
  frame_reachable vs C stk PG G tn fn inst s /\
  EVERY wf_function C.ctx_functions /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p s = eval_operand q s /\ op_taint tn p = op_taint tn q
Proof
  strip_tac >> conj_tac
  >- (`EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
        gvs[EVERY_MEM, wf_function_def] >>
      metis_tac[frameReachableAssignAliasTheory.frame_reachable_same_after_assigns_eval]) >>
  metis_tac[concretizePtrForwardingTaintTheory.ptr_reachable_same_after_assigns_taint]
QED

Theorem ld_forward_entry_alias_prov[local]:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (fn_labels fn) /\
  same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb.bb_instructions)) p q ==>
  op_prov H p = op_prov H q
Proof
  strip_tac >> drule frameHistoryInstructionsTheory.enters_block_entry_index >> strip_tac >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb'` by
    (irule MEM_lookup_block >> fs[fn_labels_def]) >> gvs[] >>
  `EVERY (\i. i.inst_opcode <> ASSIGN)
    (REVERSE (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions))` by
    (simp[rich_listTheory.EVERY_REVERSE, EVERY_MEM] >>
     qspec_then `bb.bb_instructions` mp_tac analysisSimProofsBaseTheory.phi_prefix_all_phi >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  metis_tac[simplifyCfgFrameRfTheory.scfg_same_after_nonassigns]
QED

Theorem ld_forward_alias_prov_next[local]:
  !i H. active_inst fn i s /\ t.vs_current_bb = s.vs_current_bb /\
  ALL_DISTINCT (fn_labels fn) /\
  (!p old. step_back_assign i p = SOME old ==> op_prov H' p = op_prov H old) /\
  (!bb p q. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
    op_prov H p = op_prov H q) ==>
  !bb p q. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    op_prov H' p = op_prov H' q
Proof
  rpt gen_tac >> simp[active_inst_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `p = q` >- simp[] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[fn_labels_def]) >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
  Cases_on `step_back_assign (EL s.vs_inst_idx bb.bb_instructions) p` >>
  Cases_on `step_back_assign (EL s.vs_inst_idx bb.bb_instructions) q` >>
  gvs[rich_listTheory.TAKE_SUC_BY_TAKE, REVERSE_SNOC, same_after_assigns_def] >>
  metis_tac[]
QED

Theorem ld_forward_back_prov_return[local]:
  i.inst_opcode = INVOKE /\ step_back_assign i p = SOME old ==>
  op_prov (DRESTRICT H (COMPL (set i.inst_outputs))) p = op_prov H old
Proof
  Cases_on `p` >> simp[step_back_assign_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[op_prov_def, FLOOKUP_DRESTRICT]
QED

Theorem ld_forward_prefix_alias_prov_inv[local]:
  !vs C stk PG G tn fn inst s n a U B HP H.
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H ==>
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions ==>
  MEM fn C.ctx_functions /\
  (!bb p q. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
    op_prov H p = op_prov H q) /\
  LIST_REL (\f u. MEM f.cf_fn C.ctx_functions /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
    f.cf_inst.inst_opcode = INVOKE /\
    !bb p q. lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
      same_after_assigns (REVERSE (TAKE f.cf_state.vs_inst_idx bb.bb_instructions)) p q ==>
      op_prov u.of_prov p = op_prov u.of_prov q) stk U
Proof
  ho_match_mp_tac occ_frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> disch_tac
  >- (drule lookup_function_MEM >> strip_tac >> simp[] >>
      rpt strip_tac >> irule ld_forward_entry_alias_prov >>
      goal_assum (drule_at Any) >> fs[EVERY_MEM] >> metis_tac[])
  >- (first_x_assum (drule_then strip_assume_tac) >> simp[] >>
      drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
      qspecl_then [`inst`,`H`] match_mp_tac ld_forward_alias_prov_next >>
      simp[ld_forward_back_prov] >> fs[EVERY_MEM])
  >- (first_x_assum (drule_then strip_assume_tac) >> simp[] >>
      rpt strip_tac >> irule ld_forward_entry_alias_prov >>
      goal_assum (drule_at Any) >> fs[EVERY_MEM] >> metis_tac[])
  >- (first_x_assum (drule_then strip_assume_tac) >>
      drule lookup_function_MEM >> strip_tac >> simp[] >>
      rpt strip_tac >> irule ld_forward_entry_alias_prov >>
      goal_assum (drule_at Any) >> fs[EVERY_MEM] >> metis_tac[]) >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  drule frameHistoryCfgTheory.return_binding_current_bb >> strip_tac >>
  qspecl_then [`f.cf_inst`,`u.of_prov`] match_mp_tac ld_forward_alias_prov_next >>
  simp[ld_forward_back_prov_return] >> fs[EVERY_MEM]
QED

Theorem ld_forward_prefix_alias_prov[local]:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
  op_prov H p = op_prov H q
Proof
  strip_tac >> drule_all ld_forward_prefix_alias_prov_inv >> strip_tac >>
  first_x_assum irule >> qexists_tac `bb` >> simp[]
QED

(* Replay a successful suffix backwards: no ASSIGN changes the memory, and
   the two terminal operands evaluate via their backward resolutions. *)

Theorem ld_forward_suffix_slice[local]:
  !mid s.
  EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
              LENGTH i.inst_operands = 1) mid /\
  (!k. k < LENGTH mid ==> get_instruction bb (s.vs_inst_idx + k) = SOME (EL k mid)) /\
  get_instruction bb (s.vs_inst_idx + LENGTH mid) = SOME ri /\
  ri.inst_opcode = REVERT /\ ri.inst_operands = [off;len] /\
  exec_block fuel C bb s = Abort Revert_abort u ==>
  ?x y. eval_operand (resolve_block_assigns (REVERSE mid) off) s = SOME x /\
        eval_operand (resolve_block_assigns (REVERSE mid) len) s = SOME y /\
        u.vs_returndata = read_memory (w2n x) (w2n y) s
Proof
  Induct
  >- (simp[resolve_block_assigns_def] >> rpt strip_tac >>
      qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
      simp[Once exec_block_def, step_inst_non_invoke] >>
      asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
      simp[AllCaseEqs()] >> rpt strip_tac >>
      gvs[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def,
          venomStateTheory.read_memory_def]) >>
  rpt gen_tac >> simp[] >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME h` by
    (qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, is_terminator_def, AllCaseEqs()] >> strip_tac
  >- (`?op out x. h.inst_operands = [op] /\ h.inst_outputs = [out] /\
         eval_operand op s = SOME x /\ s'' = update_var out x s` by
        metis_tac[ld_assign_success_iff] >>
      qpat_x_assum `s'' = _` SUBST_ALL_TAC >>
      first_x_assum (qspec_then `(update_var out x s) with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
      simp[arithmeticTheory.ADD_CLAUSES] >>
      (impl_tac >- (conj_tac
        >- (rpt strip_tac >>
            qpat_assum `!k. k < SUC _ ==> _` (qspec_then `SUC k` mp_tac) >>
            simp[NoAsms, arithmeticTheory.ADD_CLAUSES, EL] >>
            disch_then irule >> first_assum ACCEPT_TAC) >>
        FULL_SIMP_TAC (srw_ss()) [arithmeticTheory.ADD_CLAUSES]) ) >>
      simp[instIdxIndepTheory.eval_op_inst_idx] >>
      strip_tac >>
      rename1 `eval_operand (resolve_block_assigns _ off) _ = SOME ao` >>
      rename1 `eval_operand (resolve_block_assigns _ len) _ = SOME az` >>
      qexistsl_tac [`ao`,`az`] >>
      simp[contextCodegenRelPropsTheory.resolve_block_assigns_copy_append] >>
      conj_tac
      >- (qpat_x_assum `eval_operand (resolve_block_assigns _ off) _ = _` mp_tac >>
          Cases_on `resolve_block_assigns (REVERSE mid) off` >>
          simp[resolve_block_assigns_def, venomStateTheory.eval_operand_def, venomStateTheory.update_var_def,
               venomStateTheory.lookup_var_def, FLOOKUP_UPDATE] >> rw[] >>
          gvs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def]) >>
      conj_tac
      >- (qpat_x_assum `eval_operand (resolve_block_assigns _ len) _ = _` mp_tac >>
          Cases_on `resolve_block_assigns (REVERSE mid) len` >>
          simp[resolve_block_assigns_def, venomStateTheory.eval_operand_def, venomStateTheory.update_var_def,
               venomStateTheory.lookup_var_def, FLOOKUP_UPDATE] >> rw[] >>
          gvs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def]) >>
      gvs[venomStateTheory.read_memory_def, venomStateTheory.update_var_def]) >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Theorem ld_forward_resolve_supported[local]:
  !mid op.
  EVERY (\i. MEM i (fn_insts fn)) mid /\
  (!v. op = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v) ==>
  !v. resolve_block_assigns mid op = Var v ==>
      MEM v (fn_ir_vars fn) /\ ~retpc_var fn v
Proof
  Induct >- simp[resolve_block_assigns_def] >>
  gen_tac >> qx_gen_tac `op` >> Cases_on `op` >> simp[resolve_block_assigns_def] >> strip_tac >>
  rename1 `MEM w (fn_ir_vars fn)` >>
  IF_CASES_TAC >> simp[]
  >- (IF_CASES_TAC >> simp[] >>
      `?rd. h.inst_operands = [rd]` by fs[LENGTH_EQ_1] >>
      simp[] >>
      qpat_assum `!op. _` (qspec_then `rd` mp_tac) >>
      (impl_tac >- (rpt strip_tac >> gvs[retpc_var_def] >>
        metis_tac[lowerDloadPtrStaticTheory.fn_ir_vars_operand, copy_phi_var_assign, MEM])) >>
      simp[]) >>
  qpat_assum `!op. _` (qspec_then `Var w` mp_tac) >> simp[]
QED

Theorem ld_forward_operand_alias[local]:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  EVERY wf_function C.ctx_functions /\ ptr_discipline lo C vs /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  ld_env_agree sites fn H tn s t /\ s.vs_labels = t.vs_labels /\
  inst.inst_opcode = RETURNDATACOPY /\ MEM p inst.inst_operands /\
  (!v. p = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v) /\
  (!v. q = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v) /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q /\
  eval_operand p s = SOME x ==>
  eval_operand q s = SOME x /\ eval_operand p t = eval_operand q t
Proof
  strip_tac >> drule occ_frame_reachable_projection >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule_all ld_forward_prefix_alias_facts >> strip_tac >> simp[] >>
  `EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    gvs[wf_function_def, EVERY_MEM] >>
  drule_all ld_forward_prefix_alias_prov >> strip_tac >>
  `op_taint tn p = {}` by
    (`taint_ok fn tn inst s` by metis_tac[ptr_discipline_def] >>
     gvs[taint_ok_def] >> first_x_assum (qspec_then `p` mp_tac) >> simp[]) >>
  `?yp. eval_operand p t = SOME yp /\
        ld_value_agree sites (op_prov H p) (op_taint tn p) x yp` by
    (irule ld_env_operand_value >> qexistsl_tac [`fn`,`s`] >> simp[] >> metis_tac[]) >>
  `?yq. eval_operand q t = SOME yq /\
        ld_value_agree sites (op_prov H q) (op_taint tn q) x yq` by
    (irule ld_env_operand_value >> qexistsl_tac [`fn`,`s`] >> simp[] >> metis_tac[]) >>
  `op_taint tn q = {}` by metis_tac[] >>
  qpat_x_assum `op_prov H p = op_prov H q` SUBST_ALL_TAC >>
  Cases_on `op_prov H q` >>
  gvs[o1LowerDloadRelocationKernelTheory.ld_value_agree_def]
  >- metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
  qpat_x_assum `FLOOKUP sites _ = SOME _` mp_tac >> simp[]
QED

Theorem ld_forward_copy_invert[local]:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [dst;src;sz] /\
  exec_block fuel C bb s = Abort Revert_abort u ==>
  ?d r n. eval_operand dst s = SOME d /\ eval_operand src s = SOME r /\
          eval_operand sz s = SOME n /\ w2n r + w2n n <= LENGTH s.vs_returndata /\
          exec_block fuel C bb
            ((write_memory_with_expansion (w2n d)
                (TAKE (w2n n) (DROP (w2n r) s.vs_returndata)) s)
              with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort u
Proof
  strip_tac >> qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs(), is_terminator_def] >> strip_tac >> gvs[] >>
  metis_tac[arithmeticTheory.NOT_LESS]
QED

Theorem ld_forward_copy_content[local]:
  exec_block fuel C bb post = Abort Revert_abort u /\
  (!k. k < LENGTH mid ==> get_instruction bb (post.vs_inst_idx + k) = SOME (EL k mid)) /\
  get_instruction bb (post.vs_inst_idx + LENGTH mid) = SOME ri /\
  ri.inst_opcode = REVERT /\ ri.inst_operands = [off;len] /\
  EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
               LENGTH i.inst_operands = 1) mid /\
  eval_operand (resolve_block_assigns (REVERSE mid) off) pre = SOME d /\
  eval_operand (resolve_block_assigns (REVERSE mid) len) pre = SOME n /\
  LENGTH bytes = w2n n /\
  post = (write_memory_with_expansion (w2n d) bytes pre with vs_inst_idx := idx) ==>
  u.vs_returndata = bytes
Proof
  strip_tac >> drule_all ld_forward_suffix_slice >> strip_tac >>
  `!op. eval_operand op post = eval_operand op pre` by
    (gen_tac >> simp[instIdxIndepTheory.eval_op_inst_idx] >>
     Cases_on `op` >> simp[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
       venomStateTheory.write_memory_with_expansion_def, venomStateTheory.write_memory_def]) >>
  `x = d /\ y = n` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `u.vs_returndata = _` SUBST1_TAC >>
  qpat_x_assum `post = _` SUBST1_TAC >>
  `read_memory (w2n d) (LENGTH bytes) (write_memory_with_expansion (w2n d) bytes pre) = bytes` by
    simp[memoryReadPropsTheory.read_memory_write_self] >>
  simp[] >>
  qpat_x_assum `LENGTH bytes = _` (SUBST1_TAC o SYM) >>
  fs[venomStateTheory.read_memory_def]
QED

Theorem ld_forward_slice_layout[local]:
  revert_forward_pair bb p j /\ get_instruction bb p = SOME inst /\
  (!k. k <= j-p ==> get_instruction bb (p+k) = get_instruction bb' (q+k)) /\
  MEM bb fn.fn_blocks /\ fn_inst_wf fn ==>
  ?mid ri dst src sz off len.
    inst.inst_operands = [dst;src;sz] /\ ri.inst_operands = [off;len] /\ ri.inst_opcode = REVERT /\
    get_instruction bb' q = SOME inst /\
    get_instruction bb (SUC p + LENGTH mid) = SOME ri /\
    get_instruction bb' (SUC q + LENGTH mid) = SOME ri /\
    (!k. k < LENGTH mid ==> get_instruction bb (SUC p + k) = SOME (EL k mid)) /\
    (!k. k < LENGTH mid ==> get_instruction bb' (SUC q + k) = SOME (EL k mid)) /\
    EVERY (\i. MEM i (fn_insts fn)) mid /\
    EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
       LENGTH i.inst_operands = 1) mid /\
    same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) dst
      (resolve_block_assigns (REVERSE mid) off) /\
    same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) sz
      (resolve_block_assigns (REVERSE mid) len)
Proof
  strip_tac >> qpat_assum `revert_forward_pair _ _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >> gvs[] >>
  qabbrev_tac `mid = TAKE (j - SUC p) (DROP (SUC p) bb.bb_instructions)` >>
  `j < LENGTH bb.bb_instructions` by
    (qpat_assum `get_instruction bb j = SOME _` mp_tac >>
     simp[NoAsms, get_instruction_def, AllCaseEqs()]) >>
  `LENGTH mid = j - SUC p` by simp[Abbr `mid`, LENGTH_TAKE, LENGTH_DROP] >>
  `SUC p + LENGTH mid = j /\ SUC (LENGTH mid) <= j-p` by decide_tac >>
  `!k. k < LENGTH mid ==> get_instruction bb (SUC p + k) = SOME (EL k mid)` by
    (rpt strip_tac >> simp[get_instruction_def, Abbr `mid`, EL_TAKE, EL_DROP] >>
     `k + SUC p < LENGTH bb.bb_instructions /\ k < j - SUC p` by decide_tac >> simp[]) >>
  `!k. k <= LENGTH mid ==> get_instruction bb (SUC p + k) = get_instruction bb' (SUC q + k)` by
    (rpt strip_tac >> `SUC k <= j-p` by decide_tac >>
     qpat_assum `!k. k <= j-p ==> _` (qspec_then `SUC k` mp_tac) >>
     simp[NoAsms, arithmeticTheory.ADD_CLAUSES] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `get_instruction bb' q = SOME inst` by
    (qpat_assum `!k. k <= j-p ==> _` (qspec_then `0` mp_tac) >>
     simp[NoAsms] >> metis_tac[]) >>
  `!k. k < LENGTH mid ==> MEM (EL k mid) bb.bb_instructions /\
                           (EL k mid).inst_opcode = ASSIGN` by
    (rpt strip_tac >>
     `get_instruction bb (SUC p + k) = SOME (EL k mid)` by metis_tac[]
     >- (qpat_x_assum `get_instruction bb (SUC p + k) = SOME _` mp_tac >>
         simp[NoAsms, get_instruction_def, AllCaseEqs()] >>
         strip_tac >> simp[MEM_EL] >> qexists_tac `k + SUC p` >> simp[]) >>
     `p < SUC p + k /\ SUC p + k < j` by decide_tac >> metis_tac[]) >>
  `EVERY (\i. MEM i (fn_insts fn)) mid` by
    (simp[Once EVERY_EL, fn_insts_def, fn_insts_blocks_MEM] >>
     rpt strip_tac >> qexists_tac `bb` >> simp[] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
                         LENGTH i.inst_operands = 1) mid` by
    (simp[Once EVERY_EL] >> rpt gen_tac >> strip_tac >>
     `n < LENGTH mid` by decide_tac >>
     `MEM (EL n mid) bb.bb_instructions /\ (EL n mid).inst_opcode = ASSIGN` by metis_tac[] >>
     `inst_wf (EL n mid)` by metis_tac[fn_inst_wf_def] >>
     gvs[inst_wf_def]) >>
  `get_instruction bb (LENGTH mid + SUC p) = SOME inst2` by
    metis_tac[arithmeticTheory.ADD_COMM] >>
  `get_instruction bb' (LENGTH mid + SUC q) = SOME inst2` by
    (qpat_assum `!k. k <= LENGTH mid ==> _` (qspec_then `LENGTH mid` mp_tac) >>
     metis_tac[arithmeticTheory.ADD_COMM, arithmeticTheory.LESS_EQ_REFL]) >>
  `!k. k < LENGTH mid ==> get_instruction bb (k + SUC p) = SOME (EL k mid)` by
    metis_tac[arithmeticTheory.ADD_COMM] >>
  `!k. k < LENGTH mid ==> get_instruction bb' (k + SUC q) = SOME (EL k mid)` by
    (rpt strip_tac >> `k <= LENGTH mid` by decide_tac >>
     qpat_assum `!k. k <= LENGTH mid ==> _` (qspec_then `k` mp_tac) >>
     metis_tac[arithmeticTheory.ADD_COMM]) >>
  qexistsl_tac [`mid`,`inst2`,`p''`,`rds'`] >> asm_rewrite_tac[]
QED

Theorem ld_forward_supported_arg[local]:
  opaque_use_ok fn /\ active_inst fn inst s /\
  (inst.inst_opcode = RETURNDATACOPY \/ inst.inst_opcode = REVERT) /\
  MEM op inst.inst_operands ==>
  !v. op = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v
Proof
  strip_tac >> gen_tac >> disch_tac >>
  `MEM (Var v) inst.inst_operands` by fs[] >>
  `!x. ~retpc_use_ok inst x` by simp[unitShapeDefsTheory.retpc_use_ok_def] >>
  metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc]
QED

Theorem ld_forward_copy_application[local]:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [dst;src;sz] /\
  exec_block fuel C bb s = Abort Revert_abort u /\
  (!k. k < LENGTH mid ==> get_instruction bb (SUC s.vs_inst_idx + k) = SOME (EL k mid)) /\
  get_instruction bb (SUC s.vs_inst_idx + LENGTH mid) = SOME ri /\
  ri.inst_opcode = REVERT /\ ri.inst_operands = [off;len] /\
  EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
               LENGTH i.inst_operands = 1) mid /\
  eval_operand (resolve_block_assigns (REVERSE mid) off) s = eval_operand dst s /\
  eval_operand (resolve_block_assigns (REVERSE mid) len) s = eval_operand sz s /\
  eval_operand src s = SOME r /\ eval_operand sz s = SOME n ==>
  u.vs_returndata = TAKE (w2n n) (DROP (w2n r) s.vs_returndata)
Proof
  strip_tac >> drule_all ld_forward_copy_invert >> strip_tac >> gvs[] >>
  irule ld_forward_copy_content >>
  qexistsl_tac [`C`,`bb`,`d`,`fuel`,`SUC s.vs_inst_idx`,`len`,`mid`,`n`,`off`,
    `(write_memory_with_expansion (w2n d) (TAKE (w2n n) (DROP (w2n r) s.vs_returndata)) s)
      with vs_inst_idx := SUC s.vs_inst_idx`, `s`,`ri`] >>
  simp[LENGTH_TAKE, LENGTH_DROP] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem ld_joint_forward_revert_payload:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline lo C vs /\ opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = Abort Revert_abort s1 ==>
  ?fn' bb' t1. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block fuel C' bb' t = Abort Revert_abort t1 /\ t1.vs_returndata = s1.vs_returndata
Proof
  strip_tac >> drule ld_joint_source >> strip_tac >>
  `MEM fn C.ctx_functions` by
    (drule occ_frame_reachable_annotation >> simp[]) >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[wf_function_def, fn_labels_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[simplifyCfgFramePrefixesTheory.scfg_active_lookup] >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (qpat_x_assum `in_revert_forward _ _`
       (strip_assume_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
     gvs[] >- metis_tac[] >>
     qpat_x_assum `revert_forward_pair _ _ _`
       (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >> gvs[]) >>
  qhdtm_assum `ld_joint_boundary`
    (strip_assume_tac o REWRITE_RULE [ld_joint_boundary_def]) >>
  qhdtm_assum `ld_joint_frame`
    (strip_assume_tac o REWRITE_RULE [ld_joint_frame_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (qhdtm_assum `ld_joint_control`
       (strip_assume_tac o REWRITE_RULE [ld_joint_control_def]) >>
     drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  drule_all ld_joint_control_forward_fetch >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all ld_forward_slice_layout >> strip_tac >>
  rename1 `inst.inst_operands = [dst;src;sz]` >>
  rename1 `ri.inst_operands = [off;len]` >>
  `ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[ptr_discipline_upto_whole] >>
  `gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by simp[gas_cut_whole] >>
  `eval_operand src s = eval_operand src t` by
    (drule ld_joint_copy_scalar_operand >>
     disch_then (drule_at (Pat `gas_cut _ _ _`)) >> disch_then irule >> simp[]) >>
  `eval_operand sz s = eval_operand sz t` by
    (drule ld_joint_copy_scalar_operand >>
     disch_then (drule_at (Pat `gas_cut _ _ _`)) >> disch_then irule >> simp[]) >>
  `s.vs_labels = t.vs_labels` by fs[ld_joint_local_fields_def] >>
  `ld_env_agree sites fn H tn s t` by fs[ld_env_agree_def, op_taint_def] >>
  `?t1. exec_block fuel C' bb' t = Abort Revert_abort t1` by
    (irule ld_available_forward_abort >>
     qexistsl_tac [`C`, `{v | MEM v (fn_ir_vars fn)}`, `bb`, `dst`, `inst`,
                   `j`, `s`, `s1`, `src`, `sz`] >>
     asm_rewrite_tac[] >> simp[GSYM arithmeticTheory.ADD_COMM] >>
     conj_tac >- (rpt strip_tac >> drule ld_env_lookup_defined >> simp[]) >>
     rpt strip_tac >>
     `active_inst fn ii (s with vs_inst_idx := s.vs_inst_idx + k)` by
       (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
        qexists_tac `bb` >> simp[]) >>
     metis_tac[ld_active_operand_ir_var]) >>
  qexistsl_tac [`fn'`,`bb'`,`t1`] >> asm_rewrite_tac[] >>
  qpat_assum `exec_block fuel C bb s = _` (mp_then Any mp_tac ld_forward_copy_invert) >>
  disch_then (qspecl_then [`sz`,`src`,`inst`,`dst`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  `active_inst fn ri (s with vs_inst_idx := SUC s.vs_inst_idx + LENGTH mid)` by
    (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
     qexists_tac `bb` >> simp[] >>
     qpat_assum `get_instruction bb (SUC _ + LENGTH mid) = SOME ri` mp_tac >>
     simp[NoAsms]) >>
  `!op. MEM op ri.inst_operands ==> !v. op = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v` by
    (gen_tac >> disch_tac >>
     qpat_assum `active_inst fn ri _` (mp_then Any mp_tac ld_forward_supported_arg) >>
     disch_then (qspec_then `op` mp_tac) >> simp[]) >>
  `!op. MEM op inst.inst_operands ==> !v. op = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v` by
    (gen_tac >> disch_tac >>
     qpat_assum `active_inst fn inst s` (mp_then Any mp_tac ld_forward_supported_arg) >>
     disch_then (qspec_then `op` mp_tac) >> simp[]) >>
  `!op. MEM op ri.inst_operands ==> !v. resolve_block_assigns (REVERSE mid) op = Var v ==>
      MEM v (fn_ir_vars fn) /\ ~retpc_var fn v` by
    (gen_tac >> disch_tac >> qspec_then `REVERSE mid` mp_tac ld_forward_resolve_supported >>
     disch_then (qspec_then `op` mp_tac) >> simp[rich_listTheory.EVERY_REVERSE] >>
     qpat_assum `!op. MEM op ri.inst_operands ==> _` (qspec_then `op` mp_tac) >> simp[]) >>
  `!p q x. MEM p inst.inst_operands /\
     (!v. q = Var v ==> MEM v (fn_ir_vars fn) /\ ~retpc_var fn v) /\
     same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q /\
     eval_operand p s = SOME x ==>
     eval_operand q s = SOME x /\ eval_operand p t = eval_operand q t` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_then Any mp_tac ld_forward_operand_alias) >>
     disch_then (drule_at (Pat `ld_env_agree sites fn H tn s t`)) >>
     disch_then (drule_at (Pat `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`)) >>
     disch_then (drule_at (Pat `ptr_discipline _ _ _`)) >>
     disch_then (qspecl_then [`x`,`q`,`p`] mp_tac) >> simp[] >>
     qpat_assum `!op. MEM op inst.inst_operands ==> _` (qspec_then `p` mp_tac) >> simp[]) >>
  `eval_operand (resolve_block_assigns (REVERSE mid) off) s = eval_operand dst s /\
   eval_operand (resolve_block_assigns (REVERSE mid) off) t = eval_operand dst t` by
    (qpat_assum `!p q x. _ ==> _` (qspecl_then [`dst`,`resolve_block_assigns (REVERSE mid) off`,`d`] mp_tac) >>
     simp[MEM] >>
     qpat_assum `!op. MEM op ri.inst_operands ==> !v. resolve_block_assigns _ _ = _ ==> _`
       (qspec_then `off` mp_tac) >> simp[MEM]) >>
  rename1 `eval_operand sz t = SOME wlen` >>
  rename1 `eval_operand src t = SOME wsrc` >>
  `eval_operand src s = SOME wsrc /\ eval_operand sz s = SOME wlen` by
    metis_tac[] >>
  `eval_operand (resolve_block_assigns (REVERSE mid) len) s = eval_operand sz s /\
   eval_operand (resolve_block_assigns (REVERSE mid) len) t = eval_operand sz t` by
    (qpat_assum `!p q x. _ ==> _` (qspecl_then [`sz`,`resolve_block_assigns (REVERSE mid) len`,`wlen`] mp_tac) >>
     (impl_tac >- (asm_rewrite_tac[MEM] >> simp[] >>
       qpat_assum `!op. MEM op ri.inst_operands ==> !v. resolve_block_assigns _ _ = _ ==> _`
         (qspec_then `len` mp_tac) >> simp[MEM])) >>
     metis_tac[]) >>
  `s1.vs_returndata = TAKE (w2n wlen) (DROP (w2n wsrc) s.vs_returndata)` by
    (qpat_x_assum `exec_block fuel C' bb' t = _` kall_tac >>
     drule_all ld_forward_copy_application >> simp[]) >>
  `t1.vs_returndata = TAKE (w2n wlen) (DROP (w2n wsrc) t.vs_returndata)` by
    (drule_all ld_forward_copy_application >> simp[]) >>
  simp[]
QED

Resume ld_joint_forward_revert_empty[copy_abort]:
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Resume ld_joint_forward_revert_empty[copy_success]:
  `fn_inst_wf fn` by (fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >> metis_tac[]) >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  `inst.inst_outputs = []` by gvs[inst_wf_def] >>
  `IS_SOME (eval_operand dst s) <=> IS_SOME (eval_operand dst t)` by
    (irule ld_env_operand_defined >> metis_tac[ld_active_operand_ir_var, MEM]) >>
  `?t2. step_inst fuel C' inst t = OK t2` by
    (qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
     simp[step_inst_non_invoke] >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
     gvs[AllCaseEqs()] >>
     rpt strip_tac >> Cases_on `eval_operand dst t` >> gvs[] >> metis_tac[]) >>
  drule_all ld_forward_copy_environment >>
  disch_then (qspecl_then [`a`,`HP`] strip_assume_tac) >>
  `s''.vs_current_bb = s.vs_current_bb /\ s''.vs_vars = s.vs_vars /\
   t2.vs_vars = t.vs_vars` by
    (qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
     qpat_x_assum `step_inst fuel C' inst t = _` mp_tac >>
     simp[step_inst_non_invoke] >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
     gvs[AllCaseEqs()] >> rpt strip_tac >>
     gvs[venomStateTheory.write_memory_with_expansion_def,
         venomStateTheory.write_memory_def]) >>
  Cases_on `get_instruction bb (SUC s.vs_inst_idx)`
  >- (qpat_x_assum `exec_block fuel C bb _ = _` mp_tac >> simp[Once exec_block_def]) >>
  rename1 `get_instruction bb (SUC s.vs_inst_idx) = SOME next` >>
  `active_inst fn next (s'' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (simp[active_inst_def] >> qexists_tac `bb` >>
     gvs[get_instruction_def] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `occ_frame_reachable vs C stk PG (step_prov PG G inst s'')
     (step_taint inst s s'' tn) fn next
     (s'' with vs_inst_idx := SUC s.vs_inst_idx) n a U B HP
     (occurrence_step a HP H inst s'')` by
    (drule occ_frame_reachable_next >>
     simp[is_terminator_def, occurrence_sites_step_def] >>
     disch_then irule >> metis_tac[]) >>
  `occurrence_annotation_ok (dyn_floor C vs) n a U B HP (occurrence_step a HP H inst s'')
     stk PG (step_prov PG G inst s'')
     (s'' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`s''`,`inst`,`SUC s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
     simp[occurrence_sites_step_def]) >>
  pure_once_rewrite_tac[exec_block_def] >> pure_asm_rewrite_tac[] >>
  simp[is_terminator_def] >>
  qpat_assum `occ_frame_reachable _ _ _ _ (step_prov _ _ _ _) _ _ _ _ _ _ _ _ _ _`
    (mp_then Any mp_tac ld_available_suffix_revert_empty) >>
  disch_then irule >>
  simp[] >> rpt conj_tac
  >- (qpat_x_assum `revert_forward_pair _ _ _`
        (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
      qexistsl_tac [`j - SUC s.vs_inst_idx`,`inst2`] >>
      simp[] >>
      conj_tac
      >- (rpt strip_tac >>
          `s.vs_inst_idx < k + SUC s.vs_inst_idx /\
           k + SUC s.vs_inst_idx < j` by decide_tac >> metis_tac[]) >>
      rpt strip_tac >>
      `SUC k <= j - s.vs_inst_idx` by decide_tac >>
      qpat_x_assum `!k. k <= _ ==> _` (qspec_then `SUC k` mp_tac) >>
      gvs[arithmeticTheory.ADD_CLAUSES, NoAsms])
  >- metis_tac[]
  >- (qexists_tac `sites` >> gvs[ld_env_agree_def]) >>
  qexists_tac `dyn_floor C vs` >> gvs[]
QED

Finalise ld_joint_forward_revert_empty
