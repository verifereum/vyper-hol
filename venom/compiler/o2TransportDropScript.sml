Theory o2TransportDrop
Ancestors
  o2TransportDriver o2RemoveUnusedDropRelation o1LowerDloadOccurrence o1LowerDloadRelocationKernel
  o1LowerDloadJointRelation irSupply contextCodegenRel codegenRel ptrDiscipline venomState
  venomInst venomExecSemantics venomWf venomFnInstsProofs removeUnusedProofs o1PassContract lowerDloadPtrOrdinary
  o2RemoveUnusedDropAlloca ptrDisciplineEmptyTaint o1LowerDloadShared o1LowerDloadEnvironment
  contextActiveInstProps contextCodegenRelProps frameReachableAssignAlias
  lowerDloadPtrForward venomExecProps finite_map list rich_list pred_set

Definition drop_site_reloc_def:
  drop_site_reloc (sites : (num # num) |-> (num # num # num)) h p =
    case h of
      SOME id => (case FLOOKUP sites id of SOME (b,c,z) => SOME (c,z) | NONE => p)
    | NONE => p
End

Definition drop_ghosts_def:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' <=>
    PG' = GENLIST (\k. drop_site_reloc sites
                         (if k < LENGTH HP then EL k HP else NONE) (EL k PG))
                  (LENGTH PG) /\
    (!v. FLOOKUP G' v =
           if MEM v (fn_ir_vars target)
           then drop_site_reloc sites (FLOOKUP H v) (FLOOKUP G v) else NONE) /\
    tn'.t_var = DRESTRICT tn.t_var (set (fn_ir_vars target)) /\
    (!i. i < lo \/ fl <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
       (c + k IN tn'.t_mem <=> b + k IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
End

Definition drop_saved_frames_def:
  drop_saved_frames C' lo fl sites U stk stk' <=>
    LENGTH stk' = LENGTH stk /\ LENGTH U = LENGTH stk /\
    !k. k < LENGTH stk ==>
      lookup_function (EL k stk).cf_fn.fn_name C'.ctx_functions =
        SOME (EL k stk').cf_fn /\
      (EL k stk').cf_inst = (EL k stk).cf_inst /\
      drop_ghosts lo fl sites (EL k stk').cf_fn (EL k U).of_params (EL k U).of_prov
        (EL k stk).cf_params (EL k stk).cf_prov
        (entry_taint with t_var := (EL k stk).cf_tvar)
        (EL k stk').cf_params (EL k stk').cf_prov
        (entry_taint with t_var := (EL k stk').cf_tvar)
End

Definition drop_pair_def:
  drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    inst = j /\ active_inst target j t /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk') /\
      drop_ghosts lo (dyn_floor C vs) sites target HP H PG G tn PG' G' tn' /\
      drop_saved_frames C' lo (dyn_floor C vs) sites U stk stk'
End

Definition drop_revert_tail_def:
  drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    ?bb b e p src rds m0 tm0.
      lookup_block t.vs_current_bb target.fn_blocks = SOME bb /\
      revert_forward_pair bb b e /\ b < t.vs_inst_idx /\ t.vs_inst_idx <= e /\
      (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
      drop_pair vs C C' lo D stk PG G tn func inst s
        stk' PG' G' (tn' with t_mem := tm0) target j (t with vs_memory := m0) /\
      DISJOINT (range_bytes (memory_range_of_operands p rds t)) tn'.t_mem
End

Definition drop_rel_def:
  drop_rel vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t \/
    drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t
End

Triviality drop_image_indices:
  ld_joint_geometry sites X lo owners /\ ld_dyn_floor_ok fl lo sites X ==>
  ?origin.
    (!i. i < lo \/ fl <= i ==> origin i = i) /\
    (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
       origin (c+k) = b+k)
Proof
  simp[ld_joint_geometry_def, ld_dyn_floor_ok_def] >> strip_tac >>
  qexists_tac `\i. if i < lo \/ fl <= i then i else
    @j. ?id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z /\ i = c+k /\ j = b+k` >>
  simp[] >> rpt strip_tac >>
  `lo <= c /\ c+z <= fl` by metis_tac[] >>
  `~(c+k < lo \/ fl <= c+k)` by decide_tac >>
  simp[] >> SELECT_ELIM_TAC >>
  conj_tac >- (qexistsl_tac [`b+k`, `id`, `b`, `c`, `z`, `k`] >> simp[]) >>
  rpt strip_tac >>
  rename1 `FLOOKUP sites jd = SOME (d,e,w)` >>
  Cases_on `id = jd` >> gvs[] >>
  `c+z <= e \/ e+w <= c` by
    (`0 < z /\ 0 < w` by decide_tac >> metis_tac[]) >>
  decide_tac
QED

Theorem drop_memory_image:
  ld_joint_geometry sites X lo owners /\ ld_dyn_floor_ok fl lo sites X ==>
  ?tm tmask.
    ld_memory_agree sites lo mask sm tm /\ ld_dyn_agree fl mask sm tm /\
    (!i. i < lo \/ fl <= i ==> (i IN tmask <=> i IN mask)) /\
    (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
       (c+k IN tmask <=> b+k IN mask))
Proof
  strip_tac >> drule_all drop_image_indices >> strip_tac >>
  qexistsl_tac [`GENLIST (\i. read_byte (origin i) sm) (MAX fl (LENGTH sm))`,
    `{i | origin i IN mask}`] >>
  `!i. read_byte i (GENLIST (\k. read_byte (origin k) sm) (MAX fl (LENGTH sm))) =
        read_byte (origin i) sm` by
    (gen_tac >> Cases_on `i < MAX fl (LENGTH sm)` >>
     simp[Once read_byte_def, EL_GENLIST] >>
     `fl <= i /\ LENGTH sm <= i` by gvs[arithmeticTheory.MAX_DEF, AllCaseEqs()] >>
     simp[read_byte_def, arithmeticTheory.NOT_LESS]) >>
  simp[ld_memory_agree_def, ld_dyn_agree_def] >> rpt strip_tac >> res_tac >> simp[]
QED

Triviality drop_copy_input_not_written:
  wf_ssa func /\ wf_function func /\ MEM bb func.fn_blocks /\
  b < k /\ k < LENGTH bb.bb_instructions /\
  (EL b bb.bb_instructions).inst_opcode = RETURNDATACOPY /\
  MEM (Var v) (EL b bb.bb_instructions).inst_operands ==>
  ~MEM v (EL k bb.bb_instructions).inst_outputs
Proof
  simp[wf_ssa_def] >> rpt strip_tac >>
  `b < LENGTH bb.bb_instructions` by decide_tac >>
  `def_available_at func bb (SOME (EL b bb.bb_instructions)) v` by
    (`MEM (EL b bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
     qpat_assum `def_dominates_uses func`
       (mp_tac o Q.SPECL [`bb`, `EL b bb.bb_instructions`] o
        REWRITE_RULE [def_dominates_uses_def]) >>
     simp[] >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  fs[def_available_at_def] >>
  `def_bb = bb` by metis_tac[ssa_form_position, MEM_EL] >>
  gvs[] >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `i = k` by metis_tac[ssa_form_position] >>
  `ALL_DISTINCT (MAP (\q. q.inst_id) bb.bb_instructions)` by
    metis_tac[fn_inst_ids_block_distinct, wf_function_def] >>
  `!m n. m < LENGTH bb.bb_instructions /\ n < LENGTH bb.bb_instructions /\
          EL m bb.bb_instructions = EL n bb.bb_instructions ==> m = n` by
    (rpt strip_tac >>
     `EL m (MAP (\q. q.inst_id) bb.bb_instructions) =
       EL n (MAP (\q. q.inst_id) bb.bb_instructions)` by simp[EL_MAP] >>
     metis_tac[ALL_DISTINCT_EL_IMP, LENGTH_MAP]) >>
  res_tac >> decide_tac
QED

Triviality drop_assign_commutation:
  (!v. p = Var v \/ rds = Var v ==> ~MEM v j.inst_outputs) /\ j.inst_opcode = ASSIGN /\
  step_inst fuel C j t = OK next ==>
  step_inst fuel C j (t with vs_memory := m0) = OK (next with vs_memory := m0) /\
  step_taint j (t with vs_memory := m0) (next with vs_memory := m0) (tn with t_mem := tm0) =
    (step_taint j t next tn) with t_mem := tm0 /\
  (step_taint j t next tn).t_mem = tn.t_mem /\
  memory_range_of_operands p rds next = memory_range_of_operands p rds t
Proof
  strip_tac >>
  qpat_assum `j.inst_opcode = ASSIGN` (fn opcode =>
    qpat_assum `step_inst fuel C j t = OK next`
      (strip_assume_tac o MATCH_MP (fst (EQ_IMP_RULE (MATCH_MP
        (Q.INST [`i` |-> `j`, `s` |-> `t`, `s'` |-> `next`]
          (SPEC_ALL assign_step_success)) opcode))))) >>
  gvs[] >>
  `eval_operand op (t with vs_memory := m0) = eval_operand op t` by
    (Cases_on `op` >> fs[eval_operand_def, lookup_var_def]) >>
  `!operand. eval_operand operand (update_var out a t) =
              eval_operand operand t \/ operand = Var out` by
    (Cases >> simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     metis_tac[]) >>
  `update_var out a (t with vs_memory := m0) =
    update_var out a t with vs_memory := m0` by simp[update_var_def] >>
  `eval_operand p (update_var out a t) = eval_operand p t /\
    eval_operand rds (update_var out a t) = eval_operand rds t` by metis_tac[MEM] >>
  simp[assign_step_success, memory_range_of_operands_def] >>
  mp_tac (Q.INST [`i` |-> `j`, `s` |-> `t`] (SPEC_ALL assign_ghost_updates)) >>
  mp_tac (Q.INST [`i` |-> `j`, `s` |-> `t with vs_memory := m0`,
    `tn` |-> `tn with t_mem := tm0`] (SPEC_ALL assign_ghost_updates)) >>
  simp[op_taint_def, update_var_def]
QED

Theorem drop_assign_frame:
  wf_ssa func /\ wf_function func /\ make_ssa_input_ok func /\ MEM bb func.fn_blocks /\
  b < t.vs_inst_idx /\ t.vs_inst_idx < LENGTH bb.bb_instructions /\
  (EL b bb.bb_instructions).inst_opcode = RETURNDATACOPY /\
  (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
  j = EL t.vs_inst_idx bb.bb_instructions /\ j.inst_opcode = ASSIGN /\
  step_inst fuel C j t = OK next ==>
  step_inst fuel C j (t with vs_memory := m0) = OK (next with vs_memory := m0) /\
  step_taint j (t with vs_memory := m0) (next with vs_memory := m0) (tn with t_mem := tm0) =
    (step_taint j t next tn) with t_mem := tm0 /\
  (step_taint j t next tn).t_mem = tn.t_mem /\
  memory_range_of_operands p rds next = memory_range_of_operands p rds t
Proof
  strip_tac >> irule drop_assign_commutation >> simp[] >>
  gen_tac >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `t.vs_inst_idx`] (SPEC_ALL drop_copy_input_not_written)) >>
  gvs[]
QED

Triviality drop_copy_effects:
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [p; src; rds] /\
  inst.inst_outputs = [] /\ step_inst fuel C inst s = OK s1 ==>
  (?m. s1 = s with vs_memory := m) /\
  step_prov PG G inst s1 = G /\ occurrence_step owner HP H inst s1 = H /\
  step_taint inst s s1 tn =
    tn with t_mem := tn.t_mem DIFF range_bytes (memory_range_of_operands p rds s)
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >>
  qpat_x_assum `write_memory_with_expansion _ _ _ = s1`
    (SUBST1_TAC o SYM) >>
  Cases_on `tn` >>
  simp[write_memory_with_expansion_def, step_prov_def, occurrence_step_def, set_prov_def,
       DRESTRICT_UNIV, step_taint_def, set_var_taint_def, store_taint_def, imm_taint_def,
       adopt_reset_def, mem_taint_def, written_taint_def, step_writes_def,
       new_site_bytes_unchanged, source_memory_write_ranges_def, sized_source_write_range_def,
       memory_range_of_operands_def, taint_component_equality] >>
  metis_tac[]
QED

Triviality drop_copy_core_image:
  ld_joint_core fl lo D owners B H G sites target tn s t ==>
  ?tm tmask.
    ld_joint_core fl lo D owners B H G sites target
      (tn with t_mem := smask) (s with <|vs_memory := sm; vs_inst_idx := si|>)
      (t with <|vs_memory := tm; vs_inst_idx := ti|>) /\
    (!i. i < lo \/ fl <= i ==> (i IN tmask <=> i IN smask)) /\
    (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
       (c+k IN tmask <=> b+k IN smask))
Proof
  simp[ld_joint_core_def] >> strip_tac >>
  drule_all drop_memory_image >>
  disch_then (qspecl_then [`sm`, `smask`] strip_assume_tac) >>
  qexistsl_tac [`tm`, `tmask`] >>
  simp[ld_env_agree_def, ld_shared_agree_def, ld_joint_local_fields_def] >>
  fs[ld_env_agree_def, ld_shared_agree_def, ld_joint_local_fields_def, op_taint_def] >>
  rpt strip_tac >> res_tac
QED

Triviality drop_take_copy_prefix:
  !b e (ins : instruction list). b < e /\ e < LENGTH ins ==>
    TAKE e ins = TAKE b ins ++ EL b ins :: TAKE (e - SUC b) (DROP (SUC b) ins)
Proof
  Induct >> Cases_on `e` >> Cases_on `ins` >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Triviality drop_revert_alias:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  revert_forward_pair bb b e /\ e < LENGTH bb.bb_instructions /\
  MEM p (EL b bb.bb_instructions).inst_operands /\
  same_after_assigns (REVERSE (TAKE b bb.bb_instructions)) p
    (resolve_block_assigns
       (REVERSE (TAKE (e - SUC b) (DROP (SUC b) bb.bb_instructions))) q) ==>
  same_after_assigns (REVERSE (TAKE e bb.bb_instructions)) p q
Proof
  strip_tac >>
  `b < e /\ (EL b bb.bb_instructions).inst_opcode = RETURNDATACOPY` by
    fs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()] >>
  `!ins. MEM ins bb.bb_instructions ==> inst_wf ins` by
    (fs[fn_inst_wf_def] >> res_tac) >>
  `!r. step_back_assign (EL b bb.bb_instructions) r = SOME r` by
    (`(EL b bb.bb_instructions).inst_outputs = []` by
       (`inst_wf (EL b bb.bb_instructions)` by
         (first_x_assum irule >> simp[EL_MEM] >> decide_tac) >>
        qpat_x_assum `inst_wf (EL _ _)` mp_tac >> simp[inst_wf_def]) >>
     Cases >> simp[step_back_assign_def]) >>
  `TAKE e bb.bb_instructions = TAKE b bb.bb_instructions ++ EL b bb.bb_instructions ::
       TAKE (e - SUC b) (DROP (SUC b) bb.bb_instructions)` by
    (irule drop_take_copy_prefix >> simp[]) >>
  pop_assum SUBST1_TAC >>
  REWRITE_TAC [REVERSE_APPEND, REVERSE_DEF, SNOC_APPEND, GSYM APPEND_ASSOC, APPEND] >>
  irule same_after_assigns_copy_prefix >>
  qabbrev_tac `mid = TAKE (e - SUC b) (DROP (SUC b) bb.bb_instructions)` >>
  `!ins. MEM ins mid ==> ?k. b < k /\ k < e /\ ins = EL k bb.bb_instructions` by
    (simp[Abbr `mid`, MEM_EL, LENGTH_TAKE, LENGTH_DROP] >>
     rpt strip_tac >> rename1 `n < e - SUC b` >>
     qexists_tac `n + SUC b` >>
     fs[EL_TAKE, EL_DROP] >> decide_tac) >>
  `EVERY (\ins. ins.inst_opcode = ASSIGN) mid` by
    simp[Abbr `mid`, revert_forward_pair_middle_assigns] >>
  `resolve_block_assigns (REVERSE mid) p = p` by
    (irule resolve_block_assigns_no_write >>
     simp[EVERY_MEM, MEM_REVERSE] >> rpt strip_tac >>
     Cases_on `p` >> simp[] >>
     qpat_assum `!ins. MEM ins mid ==> _` drule >> strip_tac >> gvs[] >>
     irule drop_copy_input_not_written >>
     `k < LENGTH bb.bb_instructions` by decide_tac >> simp[] >>
     conj_tac >- (qexists_tac `fn` >> simp[]) >>
     qexists_tac `b` >> simp[]) >>
  conj_tac
  >- (simp[EVERY_REVERSE, EVERY_MEM] >> gen_tac >> strip_tac >>
      rename1 `MEM ins mid` >>
      `ins.inst_opcode = ASSIGN` by (fs[EVERY_MEM] >> res_tac) >>
      `inst_wf ins` by
        (qpat_assum `!ins. MEM ins mid ==> _` drule >> strip_tac >> gvs[] >>
         `k < LENGTH bb.bb_instructions` by decide_tac >>
         first_x_assum irule >> simp[EL_MEM]) >>
      qpat_x_assum `inst_wf ins` mp_tac >> simp[inst_wf_def]) >>
  simp[same_after_assigns_def]
QED

Theorem drop_revert_operands:
  frame_reachable vs C stk PG G tn fn j t /\ venom_wf C /\
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb b t.vs_inst_idx /\
  (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
  get_instruction bb t.vs_inst_idx = SOME j /\ j.inst_operands = [q; len] ==>
  eval_operand p t = eval_operand q t /\ eval_operand rds t = eval_operand len t /\
  memory_range_of_operands p rds t = memory_range_of_operands q len t
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    fs[venom_wf_def, wf_function_def, EVERY_MEM] >>
  `t.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb.bb_instructions)) p q /\
   same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb.bb_instructions)) rds len` by
    (conj_tac >>
     (irule drop_revert_alias >> simp[] >>
      conj_tac >- (qexists_tac `fn` >> simp[]) >>
      qexists_tac `b` >> simp[] >>
      qpat_x_assum `revert_forward_pair _ _ _`
        (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
      gvs[get_instruction_def, AllCaseEqs()])) >>
  `eval_operand p t = eval_operand q t /\ eval_operand rds t = eval_operand len t` by
    (conj_tac >> irule frame_reachable_same_after_assigns_eval >>
     qexistsl_tac [`C`, `G`, `PG`, `bb`, `fn`, `j`, `stk`, `tn`, `vs`] >> simp[]) >>
  simp[memory_range_of_operands_def]
QED

Theorem drop_copy_tail:
  drop_pair vs C C' lo D stk PG G tn func i s stk' PG' G' tn' target i t /\
  lookup_block t.vs_current_bb target.fn_blocks = SOME bb /\
  revert_forward_pair bb t.vs_inst_idx e /\ EL t.vs_inst_idx bb.bb_instructions = i /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [p; src; rds] /\ i.inst_outputs = [] /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME sb /\
  i = EL s.vs_inst_idx sb.bb_instructions /\ SUC s.vs_inst_idx < LENGTH sb.bb_instructions /\
  active_inst func i s /\
  step_inst fuel C i s = OK s1 /\ step_inst fuel' C' i t = OK t1 /\
  active_inst func next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
  active_inst target next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  drop_revert_tail vs C C' lo D stk PG (step_prov PG G i s1) (step_taint i s s1 tn)
    func next (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    stk' PG' (step_prov PG' G' i t1) (step_taint i t t1 tn') target next
    (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `drop_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  qpat_x_assum `drop_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `target' = target` by
    (qpat_x_assum `lookup_function _ _ = SOME target'` mp_tac >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  `MEM i (fn_insts target)` by metis_tac[active_inst_mem_fn_insts] >>
  `drop_control func target (s with vs_inst_idx := SUC s.vs_inst_idx)
     (t with vs_inst_idx := SUC t.vs_inst_idx)` by
    (fs[drop_frame_def] >> drule_all drop_control_next >> simp[]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[is_terminator_def] >>
  drule_all occ_frame_reachable_next >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `owner` |-> `a`] (SPEC_ALL drop_copy_effects)) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `fuel` |-> `fuel'`, `C` |-> `C'`,
     `s` |-> `t`, `s1` |-> `t1`, `PG` |-> `PG'`, `G` |-> `G'`, `tn` |-> `tn'`]
    (SPEC_ALL drop_copy_effects)) >>
  simp[] >> strip_tac >>
  gvs[occurrence_sites_step_def] >>
  rename1 `active_inst func next (s with <|vs_memory := sm; vs_inst_idx := SUC s.vs_inst_idx|>)` >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ s t`
    (strip_assume_tac o MATCH_MP (Q.INST [
      `smask` |-> `tn.t_mem DIFF range_bytes (memory_range_of_operands p rds s)`,
      `si` |-> `SUC s.vs_inst_idx`, `ti` |-> `SUC t.vs_inst_idx`]
      (SPEC_ALL drop_copy_core_image))) >>
  simp[drop_revert_tail_def] >>
  qexistsl_tac [`t.vs_inst_idx`, `e`, `p`, `src`, `rds`, `tm`, `tmask`] >>
  `SUC t.vs_inst_idx <= e` by fs[revert_forward_pair_def] >>
  `memory_range_of_operands p rds
     (t with <|vs_memory := m'; vs_inst_idx := SUC t.vs_inst_idx|>) =
   memory_range_of_operands p rds t` by
    (Cases_on `p` >> Cases_on `rds` >>
     simp[memory_range_of_operands_def, eval_operand_def, lookup_var_def]) >>
  `active_inst target next (t with <|vs_memory := tm; vs_inst_idx := SUC t.vs_inst_idx|>)` by
    (qpat_x_assum `active_inst target next _` mp_tac >> simp[active_inst_def]) >>
  `drop_control func target (s with <|vs_memory := sm; vs_inst_idx := SUC s.vs_inst_idx|>)
      (t with <|vs_memory := tm; vs_inst_idx := SUC t.vs_inst_idx|>)` by
    (qpat_x_assum `drop_control _ _ (s with vs_inst_idx := _) _` mp_tac >>
     simp[drop_control_def] >> strip_tac >> qexists_tac `sb` >> fs[]) >>
  simp[DISJOINT_DIFF, drop_pair_def] >>
  qexistsl_tac [`n`, `a`, `U`, `B`, `HP`, `H`, `sites`] >>
  simp[drop_boundary_def, drop_ghosts_def] >>
  fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def, drop_frame_def,
     ld_params_agree_def, ld_joint_allocas_def, drop_ghosts_def] >>
  Cases_on `stk'` >> fs[sortingTheory.SORTED_DEF] >>
  rpt strip_tac >> res_tac
QED
