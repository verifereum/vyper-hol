Theory o2RemoveUnusedDropAlloca
Ancestors
  o2RemoveUnusedDropRelation o1LowerDloadRelocationKernel o1LowerDloadOccurrence
  o1LowerDloadJointRelation o1LowerDloadEnvironment o1LowerDloadShared
  o1LowerDloadPairedAllocation o1LowerDloadMapEvolution o1LowerDloadJointGeometry
  frameRelocationMemory ptrDiscipline venomExecSemantics venomState venomInst
  irSupply list finite_map pred_set words sorting passSharedProps contextCodegenRel
  o1PassContract venomWf venomWfProps o1LowerDloadStackFrontier relation
  lowerDloadPtrRawReachable venomExecProps venomInstIdsProps

Triviality drop_var_witness:
  MEM v (fn_ir_vars fn) ==>
  ?bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
    (MEM v inst.inst_outputs \/ MEM (Var v) inst.inst_operands)
Proof
  simp[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def, MEM_FLAT, MEM_MAP,
       PULL_EXISTS, inst_uses_def, MEM_operand_vars_eq_Var]
QED

Theorem drop_output_absent:
  unused_alloca_drop func target /\ ssa_form func /\
  MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\ ~MEM inst (fn_insts target) /\
  MEM v inst.inst_outputs ==>
  ~MEM v (fn_ir_vars target)
Proof
  strip_tac >>
  qpat_x_assum `unused_alloca_drop _ _` (strip_assume_tac o REWRITE_RULE [unused_alloca_drop_def]) >>
  `!ins. MEM ins (fn_insts target) <=>
    (?blk. MEM blk func.fn_blocks /\ MEM ins blk.bb_instructions /\ ~Q ins)` by
    (gvs[fn_insts_def, fn_insts_blocks_MEM, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  `Q inst` by metis_tac[] >>
  strip_tac >>
  drule drop_var_witness >> strip_tac >>
  gvs[MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[ssa_form_output_unique]
QED

Theorem drop_control_next:
  drop_control func target s t /\ inst = EL s.vs_inst_idx bb.bb_instructions /\
  SUC s.vs_inst_idx < LENGTH bb.bb_instructions /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
  drop_control func target (s with vs_inst_idx := SUC s.vs_inst_idx)
    (t with vs_inst_idx := if MEM inst (fn_insts target)
                           then SUC t.vs_inst_idx else t.vs_inst_idx)
Proof
  simp[drop_control_def] >> rpt strip_tac >> gvs[] >>
  Cases_on `MEM (EL s.vs_inst_idx bb.bb_instructions) (fn_insts target)` >> simp[]
  >- (mp_tac (Q.ISPECL [`bb.bb_instructions`, `\i. MEM i (fn_insts target)`,
                         `s.vs_inst_idx`] filter_take_keep) >> simp[]) >>
  mp_tac (Q.ISPECL [`bb.bb_instructions`, `\i. MEM i (fn_insts target)`,
                    `s.vs_inst_idx`] filter_take_nop) >> simp[]
QED

Triviality drop_alloca_taint_fields:
  inst.inst_opcode = ALLOCA /\ inst.inst_outputs = [out] /\
  inst.inst_operands = [Lit amount] ==>
  step_taint inst s s1 tn = tn with
    <|t_var := tn.t_var |+ (out,{}); t_mem := mem_taint tn inst s s1|>
Proof
  Cases_on `tn` >>
  simp[step_taint_def, set_var_taint_def, out_taint_def, eval_operand_def,
       store_taint_def, adopt_reset_def, imm_taint_def, taint_component_equality]
QED

Triviality drop_alloca_ghost:
  inst.inst_opcode = ALLOCA /\ inst.inst_outputs = [out] /\
  FLOOKUP s1.vs_allocas inst.inst_id = SOME (b,z) ==>
  occurrence_step a HP H inst s1 = H |+ (out,(a,inst.inst_id))
Proof
  simp[occurrence_step_def, occurrence_out_def, set_prov_def]
QED

Theorem drop_alloca_skip_core:
  ld_joint_core fl lo D owners B H G sites target tn s t /\
  occurrence_allocas_ok B a s /\ MEM a owners /\ ~MEM out (fn_ir_vars target) /\
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit amount] /\
  inst.inst_outputs = [out] /\ step_inst fuel C inst s = OK s1 ==>
  ld_joint_core fl lo D owners (occurrence_sites_step a B inst s1)
    (occurrence_step a HP H inst s1) (step_prov PG G inst s1)
    sites target (step_taint inst s s1 tn) s1 t
Proof
  strip_tac >>
  `occurrence_env_ok fl B owners H G` by fs[ld_joint_core_def] >>
  drule_all occurrence_step_alloca_erasure >> strip_tac >>
  `exec_alloca inst s amount = OK s1` by metis_tac[lower_dload_step_alloca] >>
  `?b z. FLOOKUP s1.vs_allocas inst.inst_id = SOME (b,z)` by
    (qpat_x_assum `exec_alloca _ _ _ = _` mp_tac >>
     simp[exec_alloca_def, AllCaseEqs()] >> rpt strip_tac >>
     gvs[update_var_def, FLOOKUP_UPDATE]) >>
  drule_all (Q.INST [`a` |-> `a`, `HP` |-> `HP`, `H` |-> `H`] drop_alloca_ghost) >>
  strip_tac >>
  drule_all (Q.INST [`tn` |-> `tn`, `s` |-> `s`, `s1` |-> `s1`]
    drop_alloca_taint_fields) >> strip_tac >>
  `tn.t_mem SUBSET mem_taint tn inst s s1` by simp[allocation_mem_taint] >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def]) >>
  drule exec_alloca_memory >> strip_tac >>
  asm_rewrite_tac[ld_joint_core_def] >> simp[] >> rpt conj_tac
  >- metis_tac[occurrence_sites_step_preserves]
  >- (qpat_x_assum `exec_alloca _ _ _ = _` mp_tac >>
      qpat_x_assum `ld_env_agree _ _ _ _ _ _` mp_tac >>
      simp[exec_alloca_def, AllCaseEqs(), ld_env_agree_def, op_taint_def,
           update_var_def, FLOOKUP_UPDATE] >>
      rpt strip_tac >> gvs[FLOOKUP_UPDATE] >> metis_tac[])
  >- (qpat_x_assum `exec_alloca _ _ _ = _` mp_tac >>
      simp[exec_alloca_def, AllCaseEqs()] >> strip_tac >>
      gvs[ld_joint_local_fields_def, update_var_def])
  >- (asm_rewrite_tac[] >> irule ld_memory_agree_mono >> metis_tac[])
  >- (fs[ld_dyn_agree_def, SUBSET_DEF] >> metis_tac[])
  >> qpat_x_assum `exec_alloca _ _ _ = _` mp_tac >>
  simp[exec_alloca_def, AllCaseEqs()] >> strip_tac >>
  gvs[ld_shared_agree_def, update_var_def]
QED

Theorem drop_retained_alloca_lookup:
  drop_frame sites lo a func target HP s t /\ occurrence_allocas_ok B a s /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> FLOOKUP B id = SOME (b,z)) /\
  MEM aid (fn_ir_inst_ids target) ==>
  (FLOOKUP s.vs_allocas aid = NONE <=> FLOOKUP t.vs_allocas aid = NONE) /\
  (!b z. FLOOKUP s.vs_allocas aid = SOME (b,z) ==>
     ?c. FLOOKUP t.vs_allocas aid = SOME (c,z) /\ FLOOKUP sites (a,aid) = SOME (b,c,z))
Proof
  simp[drop_frame_def, ld_joint_allocas_def, occurrence_allocas_ok_def] >>
  strip_tac >>
  `!b z. FLOOKUP s.vs_allocas aid = SOME (b,z) ==>
         ?c. FLOOKUP t.vs_allocas aid = SOME (c,z) /\
             FLOOKUP sites (a,aid) = SOME (b,c,z)` by
    (rpt strip_tac >>
     qpat_x_assum `!aid b z. MEM _ _ /\ FLOOKUP _ _ = SOME _ ==> _` (qspecl_then [`aid`,`b`,`z`] mp_tac) >>
     simp[] >> strip_tac >> qexists_tac `c` >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (eq_tac >> strip_tac
      >- (Cases_on `FLOOKUP t.vs_allocas aid` >> simp[] >>
          rename1 `FLOOKUP t.vs_allocas aid = SOME pair` >> PairCases_on `pair` >>
          `?b. FLOOKUP sites (a,aid) = SOME (b,pair0,pair1)` by metis_tac[] >>
          `FLOOKUP B (a,aid) = SOME (b,pair1)` by metis_tac[] >>
          qpat_assum `!aid. FLOOKUP B (a,aid) = _` (qspec_then `aid` mp_tac) >> simp[]) >>
      Cases_on `FLOOKUP s.vs_allocas aid` >> simp[] >>
      rename1 `FLOOKUP s.vs_allocas aid = SOME pair` >> PairCases_on `pair` >>
      gvs[] >> qpat_x_assum `!aid c z. FLOOKUP t.vs_allocas aid = SOME _ <=> _`
        (qspecl_then [`aid`,`c`,`pair1`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Triviality drop_alloca_write_env:
  ld_env_agree sites target H tn s t /\ FLOOKUP sites key = SOME (b,c,z) ==>
  ld_env_agree sites target (H |+ (out,key))
    (tn with <|t_mem := mask; t_var := tn.t_var |+ (out,{})|>)
    (update_var out (n2w b) s) (update_var out (n2w c) t)
Proof
  simp[ld_env_agree_def, op_taint_def, update_var_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >>
  Cases_on `v = out` >> gvs[ld_value_agree_pointer, WORD_ADD_SUB2] >>
  metis_tac[]
QED

Theorem drop_alloca_repeated_step:
  ld_env_agree sites target H tn s t /\ lo <= t.vs_alloca_next /\
  t.vs_alloca_next <= s.vs_alloca_next /\ FLOOKUP sites (a,inst.inst_id) = SOME (b,c,z) /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (b,z) /\
  FLOOKUP t.vs_allocas inst.inst_id = SOME (c,z) /\
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit amount] /\
  inst.inst_outputs = [out] ==>
  ?s1 t1. step_inst fuel C inst s = OK s1 /\ step_inst fuel C' inst t = OK t1 /\
    ld_env_agree sites target (occurrence_step a HP H inst s1)
      (step_taint inst s s1 tn) s1 t1 /\
    mem_taint tn inst s s1 = tn.t_mem /\
    s1.vs_alloca_next = s.vs_alloca_next /\ t1.vs_alloca_next = t.vs_alloca_next /\
    s1.vs_allocas = s.vs_allocas /\ t1.vs_allocas = t.vs_allocas
Proof
  strip_tac >>
  qexistsl_tac [`update_var out (n2w b) s`, `update_var out (n2w c) t`] >>
  imp_res_tac lower_dload_step_alloca >> imp_res_tac drop_alloca_taint_fields >>
  simp[exec_alloca_def] >>
  conj_tac
  >- (simp[occurrence_step_def, occurrence_out_def, set_prov_def, drop_alloca_taint_fields] >>
      irule drop_alloca_write_env >> metis_tac[]) >>
  irule exec_alloca_cached_taint >> simp[exec_alloca_def] >> metis_tac[]
QED

Theorem drop_alloca_fresh_step:
  ld_env_agree sites target H tn s t /\
  ld_memory_agree sites lo tn.t_mem s.vs_memory t.vs_memory /\
  lo <= t.vs_alloca_next /\ t.vs_alloca_next <= s.vs_alloca_next /\
  (a,inst.inst_id) NOTIN FDOM sites /\
  FLOOKUP s.vs_allocas inst.inst_id = NONE /\ FLOOKUP t.vs_allocas inst.inst_id = NONE /\
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit amount] /\
  inst.inst_outputs = [out] /\
  sites' = sites |+ ((a,inst.inst_id),(s.vs_alloca_next,t.vs_alloca_next,w2n amount)) ==>
  ?s1 t1. step_inst fuel C inst s = OK s1 /\ step_inst fuel C' inst t = OK t1 /\
    ld_env_agree sites' target (occurrence_step a HP H inst s1) (step_taint inst s s1 tn) s1 t1 /\
    ld_memory_agree sites' lo (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory /\
    s1.vs_alloca_next = s.vs_alloca_next + w2n amount /\
    t1.vs_alloca_next = t.vs_alloca_next + w2n amount /\
    lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
    s1.vs_allocas = s.vs_allocas |+ (inst.inst_id,(s.vs_alloca_next,w2n amount)) /\
    t1.vs_allocas = t.vs_allocas |+ (inst.inst_id,(t.vs_alloca_next,w2n amount))
Proof
  strip_tac >>
  qabbrev_tac `sp = s with <|
    vs_allocas := s.vs_allocas |+ (inst.inst_id,(s.vs_alloca_next,w2n amount));
    vs_alloca_next := s.vs_alloca_next + w2n amount |>` >>
  qabbrev_tac `tp = t with <|
    vs_allocas := t.vs_allocas |+ (inst.inst_id,(t.vs_alloca_next,w2n amount));
    vs_alloca_next := t.vs_alloca_next + w2n amount |>` >>
  `exec_alloca inst s amount = OK (update_var out (n2w s.vs_alloca_next) sp)` by
    simp[Abbr`sp`,exec_alloca_def] >>
  `exec_alloca inst t amount = OK (update_var out (n2w t.vs_alloca_next) tp)` by
    simp[Abbr`tp`,exec_alloca_def] >>
  `mem_taint tn inst s (update_var out (n2w s.vs_alloca_next) sp) =
      tn.t_mem UNION {i | s.vs_alloca_next <= i /\ i < s.vs_alloca_next + w2n amount}` by
    (irule exec_alloca_fresh_taint >> simp[]) >>
  qexistsl_tac [`update_var out (n2w s.vs_alloca_next) sp`, `update_var out (n2w t.vs_alloca_next) tp`] >>
  imp_res_tac lower_dload_step_alloca >> imp_res_tac drop_alloca_taint_fields >>
  simp[drop_alloca_taint_fields, Abbr`sp`, Abbr`tp`] >>
  simp[occurrence_step_def, occurrence_out_def, set_prov_def, FLOOKUP_UPDATE] >>
  rpt conj_tac
  >- (irule drop_alloca_write_env >>
      simp[FLOOKUP_UPDATE, ld_env_agree_def, op_taint_def] >>
      fs[ld_env_agree_def, op_taint_def] >> rpt strip_tac >>
      irule ld_value_agree_extend >> simp[])
  >- (`{i | s.vs_alloca_next <= i /\ i < s.vs_alloca_next + w2n amount} =
        {s.vs_alloca_next+j | j < w2n amount}` by
        (simp[EXTENSION] >> gen_tac >> eq_tac >> strip_tac
         >- (qexists_tac `x - s.vs_alloca_next` >> decide_tac) >>
         decide_tac) >>
      `ld_memory_agree
          (sites |+ ((a,inst.inst_id),(s.vs_alloca_next,t.vs_alloca_next,w2n amount)))
          lo (tn.t_mem UNION {s.vs_alloca_next+j | j < w2n amount}) s.vs_memory t.vs_memory` by
        (irule ld_memory_agree_extend >> simp[]) >>
      gvs[]) >>
  decide_tac
QED

Triviality drop_saved_site_frontiers:
  !U stk ts. drop_saved C' sites lo U stk ts /\
    EVERY (\f. f.cf_state.vs_alloca_next <= N) stk /\
    EVERY (\t. t.vs_alloca_next <= M) ts ==>
    !owner aid b c z. MEM owner (MAP (\u. u.of_owner) U) /\
      FLOOKUP sites (owner,aid) = SOME (b,c,z) ==> b+z <= N /\ c+z <= M
Proof
  Induct >> simp[drop_saved_def] >> rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!stk ts. drop_saved _ _ _ _ stk ts /\ _ ==> _`
    (qspecl_then [`fs`,`rest`] mp_tac) >> simp[] >> strip_tac >>
  fs[drop_frame_def] >> rpt strip_tac >> gvs[] >>
  res_tac >> decide_tac
QED

Theorem drop_site_frontiers:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts ==>
  !id b c z. FLOOKUP sites id = SOME (b,c,z) ==>
    b+z <= s.vs_alloca_next /\ c+z <= t.vs_alloca_next
Proof
  strip_tac >> fs[drop_boundary_def] >>
  drule ld_occ_saved_frontiers >> strip_tac >>
  `EVERY (\u. u.vs_alloca_next <= t.vs_alloca_next) ts` by
    fs[SORTED_EQ, transitive_def, EVERY_MEM] >>
  mp_tac (Q.SPECL [`U`,`stk`,`ts`] (Q.INST
    [`N` |-> `(s:venom_state).vs_alloca_next`, `M` |-> `(t:venom_state).vs_alloca_next`]
    drop_saved_site_frontiers)) >> simp[] >> strip_tac >>
  `!id. id IN FDOM sites ==> MEM (FST id) (a::MAP (\u. u.of_owner) U)` by
    fs[ld_joint_core_def, ld_joint_geometry_def] >>
  gen_tac >> PairCases_on `id` >> rpt strip_tac >>
  `id0 = a \/ MEM id0 (MAP (\u. u.of_owner) U)` by (
    qpat_x_assum `!id. id IN FDOM sites ==> _` (qspec_then `(id0,id1)` mp_tac) >>
    fs[FLOOKUP_DEF, AllCaseEqs()]) >>
  fs[drop_frame_def] >> metis_tac[]
QED

Theorem drop_extend_geometry:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts /\
  (a,inst.inst_id) NOTIN FDOM sites /\
  s.vs_alloca_next + bytes_n < dimword (:256) /\
  s.vs_alloca_next + bytes_n <= dyn_floor C vs ==>
  ld_joint_geometry
    (sites |+ ((a,inst.inst_id),(s.vs_alloca_next,t.vs_alloca_next,bytes_n)))
    (FEMPTY : (num # num) |-> (num # num)) lo (a::MAP (\u. u.of_owner) U) /\
  ld_dyn_floor_ok (dyn_floor C vs) lo
    (sites |+ ((a,inst.inst_id),(s.vs_alloca_next,t.vs_alloca_next,bytes_n)))
    (FEMPTY : (num # num) |-> (num # num))
Proof
  strip_tac >>
  drule drop_site_frontiers >> strip_tac >>
  fs[drop_boundary_def, drop_frame_def, ld_joint_core_def] >>
  conj_tac
  >- (irule ld_joint_geometry_extend_frontiers >> simp[] >>
      rpt conj_tac >> rpt strip_tac >> res_tac >> decide_tac) >>
  fs[ld_dyn_floor_ok_def] >>
  simp[FLOOKUP_UPDATE] >> rpt gen_tac >> IF_CASES_TAC >>
  gvs[] >> rpt strip_tac >> res_tac >> decide_tac
QED

Triviality drop_id_absent:
  unused_alloca_drop func target /\ fn_inst_ids_distinct func /\
  MEM inst (fn_insts func) /\ ~MEM inst (fn_insts target) ==>
  ~MEM inst.inst_id (fn_ir_inst_ids target)
Proof
  strip_tac >> strip_tac >>
  `?j. MEM j (fn_insts target) /\ j.inst_id = inst.inst_id` by
    (fs[fn_ir_inst_ids_def, block_ir_inst_ids_def, MEM_MAP, MEM_FLAT, PULL_EXISTS,
        fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM j (fn_insts func)` by
    (gvs[unused_alloca_drop_def, fn_insts_def, fn_insts_blocks_MEM, MEM_MAP, MEM_FILTER,
        PULL_EXISTS] >> metis_tac[]) >>
  `j = inst` by (irule fn_inst_ids_distinct_inj >> metis_tac[]) >>
  gvs[]
QED

Theorem drop_alloca_skip_next:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts /\
  wf_function func /\ ssa_form func /\
  lookup_function func.fn_name C'.ctx_functions = SOME target /\
  ~MEM inst (fn_insts target) /\
  active_inst func inst s /\
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit amount] /\
  inst.inst_outputs = [out] /\ step_inst fuel C inst s = OK s1 /\
  active_inst func next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
  s1.vs_alloca_next < dimword (:256) ==>
  drop_boundary vs C C' lo D stk PG (step_prov PG G inst s1)
    (step_taint inst s s1 tn) func next
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t n a U
    (occurrence_sites_step a B inst s1) HP (occurrence_step a HP H inst s1) sites ts
Proof
  strip_tac >>
  `exec_alloca inst s amount = OK s1` by metis_tac[lower_dload_step_alloca] >>
  `s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
   s1.vs_params = s.vs_params /\ s.vs_alloca_next <= s1.vs_alloca_next /\
   !id. id <> inst.inst_id ==> FLOOKUP s1.vs_allocas id = FLOOKUP s.vs_allocas id` by
    (qpat_x_assum `exec_alloca _ _ _ = _` mp_tac >>
     simp[exec_alloca_def, AllCaseEqs()] >> rpt strip_tac >>
     gvs[update_var_def, FLOOKUP_UPDATE]) >>
  fs[drop_boundary_def] >>
  `fn_inst_ids_distinct func /\ ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    (irule active_inst_block_lookup >> simp[]) >>
  `?bb'. lookup_block s.vs_current_bb func.fn_blocks = SOME bb' /\
         get_instruction bb' (SUC s.vs_inst_idx) = SOME next` by
    (mp_tac (Q.INST [`s` |-> `s1 with vs_inst_idx := SUC s.vs_inst_idx`,
       `inst` |-> `next`, `fn` |-> `func`] active_inst_block_lookup) >> gvs[]) >>
  `MEM inst (fn_insts func) /\ MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs(), fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[lookup_block_MEM, MEM_EL]) >>
  `~MEM inst.inst_id (fn_ir_inst_ids target)` by metis_tac[drop_id_absent] >>
  `~MEM out (fn_ir_vars target)` by (irule drop_output_absent >> qexistsl_tac [`bb`, `func`, `inst`] >> simp[]) >>
  `drop_control func target (s1 with vs_inst_idx := SUC s.vs_inst_idx) t` by
    (fs[drop_frame_def, get_instruction_def, AllCaseEqs()] >>
     `inst = EL s.vs_inst_idx bb'.bb_instructions` by metis_tac[] >>
     qpat_x_assum `EL _ _ = inst` kall_tac >>
     drule_all drop_control_next >>
     simp[drop_control_def] >> strip_tac >> qexists_tac `bb` >> gvs[]) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    simp[is_terminator_def] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (irule occ_frame_reachable_next >> metis_tac[])
  >- (irule occurrence_annotation_next >> simp[] >> metis_tac[])
  >- (fs[drop_frame_def, ld_params_agree_def] >> rpt strip_tac
      >- (`aid <> inst.inst_id` by metis_tac[] >> metis_tac[]) >>
      res_tac >> decide_tac)
  >> (
    `occurrence_allocas_ok B a s` by fs[occurrence_annotation_ok_def] >>
    `MEM a (a::MAP (\u. u.of_owner) U)` by simp[] >>
    drule_all drop_alloca_skip_core >> disch_then (qspecl_then [`PG`, `HP`] mp_tac)) >>
  simp[occurrence_annotation_ok_def, ld_joint_core_def, ld_env_agree_def,
       ld_joint_local_fields_def, ld_shared_agree_def] >> strip_tac >>
  qpat_assum `s1.vs_call_ctx = t.vs_call_ctx` (fn th => rewrite_tac [GSYM th]) >> simp[]
QED
