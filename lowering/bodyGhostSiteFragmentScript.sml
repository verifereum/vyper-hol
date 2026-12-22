Theory bodyGhostSiteFragment
Ancestors
  bodyInvParamPrefix bodyInvSplit gasOriginGhostSitePlacement compilerInstructionSuffix
  fragGasOriginPtr fragExec loweringShapeDefs ptrDiscipline ptrSafeRun venomState venomInst list
  ctorCallFreeValues ctorCallFreeRules exprLowering loweringParamPrefix callLayoutDefs

Theorem ghost_sites_placed_path_at_body_opcode:
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK t,G',tn') /\
  contract_inv mods exps ctx cenv cx /\ MEM func ctx.ctx_functions /\
  alloca_inv s /\ ghost_sites_placed ctx G s /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~MEM inst.inst_opcode [ASSIGN; PARAM; ALLOCA; MSTORE; RETPC_PARAM] ==>
  ghost_sites_placed ctx G' t
Proof
  strip_tac >>
  drule_all_then strip_assume_tac contract_inv_function_entry_prologue >>
  fs[params_in_entry_prologue_def] >>
  drule gas_origin_ptr_path_entry_interval_ghost_sites_placed >> simp[] >>
  disch_then irule >> qx_genl_tac [`k`,`at`] >> strip_tac >>
  `bb = HD func.fn_blocks` by
    gvs[lookup_block_def, FIND_thm] >>
  `LENGTH prologue <= s.vs_inst_idx` by
    (CCONTR_TAC >>
     `s.vs_inst_idx < LENGTH prologue` by decide_tac >>
     fs[get_instruction_def, EL_APPEND_EQN, EVERY_EL, AllCaseEqs()] >>
     metis_tac[]) >>
  `~(k < LENGTH prologue)` by decide_tac >>
  `MEM at code` by
    (simp[MEM_EL] >> qexists_tac `k - LENGTH prologue` >>
     gvs[get_instruction_def, EL_APPEND_EQN, AllCaseEqs()] >> decide_tac) >>
  fs[no_param_insts_def, EVERY_MEM, is_param_opcode_iff] >>
  qpat_assum `!i. MEM i code ==> _` (qspec_then `at` mp_tac) >> simp[]
QED

Theorem ghost_sites_placed_compiled_fragment:
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  contract_inv mods exps ctx ce cx /\ MEM fn ctx.ctx_functions /\
  alloca_inv s /\ ghost_sites_placed ctx G s /\
  cs_extends sa sb /\ fn_has_code sa sb fn /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  EVERY (\inst. inst.inst_opcode <> PARAM) (added_insts sa sb) ==>
  ghost_sites_placed ctx H t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac contract_inv_function_entry_prologue >>
  fs[params_in_entry_prologue_def] >>
  drule gas_origin_ptr_path_entry_interval_ghost_sites_placed >> simp[] >>
  disch_then irule >> rpt strip_tac >>
  `lookup_block sa.cs_current_bb fn.fn_blocks = SOME (HD fn.fn_blocks)` by
    gvs[lookup_block_def, FIND_thm] >>
  `MEM inst (added_insts sa sb)` by
    (irule fragment_start_block_instruction_added >> simp[] >>
     qexistsl_tac [`HD fn.fn_blocks`, `fn`, `k`] >>
     simp[lookup_block_def, FIND_thm] >> metis_tac[]) >>
  qpat_assum `EVERY _ (added_insts sa sb)`
    (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[]
QED

Theorem no_param_fragment_append:
  cs_extends a b /\ fn_has_code a b fn /\
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts a b) /\
  cs_extends b c /\ fn_has_code b c fn /\
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts b c) ==>
  cs_extends a c /\ fn_has_code a c fn /\
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts a c)
Proof
  strip_tac >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[] >> metis_tac[compileEnvTheory.cs_extends_trans, fn_has_code_append]
QED

Theorem added_insts_unwrap_value_no_param:
  unwrap_value ce vv sa = (op,sb) ==>
  EVERY (\inst. inst.inst_opcode <> PARAM) (added_insts sa sb)
Proof
  disch_tac >> rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
  mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
    `prefix_len` |-> `LENGTH (state_insts sa)`, `st` |-> `sa`]
    opcode_every_unwrap_value) >>
  simp[state_inst_suffix_def, DROP_LENGTH_NIL]
QED
