Theory bodyGhostSiteFragment
Ancestors
  bodyInvParamPrefix bodyInvSplit gasOriginGhostSitePlacement compilerInstructionSuffix
  fragGasOriginPtr fragExec loweringShapeDefs ptrDiscipline ptrSafeRun venomState venomInst list
  ctorCallFreeValues ctorCallFreeRules exprLowering

Theorem ghost_sites_placed_path_at_nonparam:
  gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK t,G',tn') /\
  contract_inv mods exps ctx c cx /\ MEM func ctx.ctx_functions /\
  alloca_inv s /\ ghost_sites_placed ctx G s /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode <> PARAM ==>
  ghost_sites_placed ctx G' t
Proof
  strip_tac >>
  drule_all_then strip_assume_tac bodyInvParamPrefixTheory.contract_inv_function_param_prefix >>
  drule gasOriginGhostSitePlacementTheory.gas_origin_ptr_path_after_params_ghost_sites_placed >>
  simp[NoAsms] >>
  impl_tac >-
    (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     disch_tac >>
     `bb = HD func.fn_blocks` by
       (qpat_assum `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` mp_tac >>
        qpat_assum `s.vs_current_bb = _` (once_rewrite_tac o single) >>
        Cases_on `func.fn_blocks` >>
        simp[venomInstTheory.lookup_block_def, FIND_thm]) >>
     qexists `inst` >> gvs[]) >>
  disch_then ACCEPT_TAC
QED

Theorem ghost_sites_placed_compiled_fragment:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  contract_inv mods exps ctx ce cx /\ MEM fn ctx.ctx_functions /\
  alloca_inv s /\ ghost_sites_placed ctx G s /\
  cs_extends sa sb /\ fn_has_code sa sb fn /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  EVERY (\inst. inst.inst_opcode <> PARAM) (added_insts sa sb) ==>
  ghost_sites_placed ctx H t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac contract_inv_function_param_prefix >>
  qpat_assum `gas_origin_ptr_path _ _ _ _`
    (fn path => irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      gas_origin_ptr_path_fragment_ghost_sites_placed) path)) >>
  simp[] >> rpt strip_tac >>
  `MEM inst (added_insts sa sb)` by
    (match_mp_tac (Q.INST [`bb` |-> `bb`, `fn` |-> `fn`]
       fragment_first_instruction_added) >> simp[]) >>
  qpat_assum `EVERY _ (added_insts sa sb)`
    (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]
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
