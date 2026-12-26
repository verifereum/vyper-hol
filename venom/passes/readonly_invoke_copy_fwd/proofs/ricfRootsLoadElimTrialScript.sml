Theory ricfRootsLoadElimTrial
Ancestors
  ricfRootsJointTrial o2DallocaRootIsolationDefs loadElimPointerInclusionScratch
  pointerClosure pointerClosureInclusionScratch pointerConfinedDefs ptrDiscipline o2PtrRow
  loadElimDefs loadElimRoundStructure loadElimOriginHelpers loadElimKeyShapeInvariant
  passTransform passSharedDefs venomInst venomWf venomFnInstsProofs
  o1ContractMakeSsaPtrOk unitShapeDefs list pred_set

Triviality le_joint_round_forward:
  le_configured_context ctx /\ MEM i (fn_insts fn) /\
  (MEM i.inst_opcode [ALLOCA;DALLOCA;PARAM] \/ is_pointer_preserving_op i.inst_opcode) ==>
  MEM i (fn_insts (FST (load_elim_one su ctx g result original fn)))
Proof
  strip_tac >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn` >> PairCases_on `r` >>
  drule le_round_blocks >> strip_tac >>
  fs[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  drule_all LIST_REL_MEM_IMP >> strip_tac >> gvs[] >>
  drule_all LIST_REL_MEM_IMP >> strip_tac >> gvs[] >>
  `load_elim_inst (ctx with lctx_dfg := graph) selected ll i = i` by
    (irule load_elim_inst_unchanged >>
     fs[le_configured_context_def,memory_config_def,storage_config_def,
        transient_config_def,dload_config_def,calldataload_config_def] >>
     Cases_on `i.inst_opcode` >> gvs[is_pointer_preserving_op_def]) >>
  qexists_tac `y` >> fs[MEM_APPEND]
QED

Triviality le_joint_config_dfg[simp]:
  le_configured_context (ctx with lctx_dfg := graph) <=> le_configured_context ctx
Proof
  simp[le_configured_context_def]
QED

Triviality le_joint_supplied_forward:
  MEM i (fn_insts fn) /\
  (MEM i.inst_opcode [ALLOCA;DALLOCA;PARAM] \/ is_pointer_preserving_op i.inst_opcode) ==>
  MEM i (fn_insts (FST (load_elim_function_supplied su fn)))
Proof
  strip_tac >>
  simp[load_elim_function_supplied_def,pairTheory.ELIM_UNCURRY] >>
  ntac 5 (irule le_joint_round_forward >>
     simp[le_mk_load_context_configured])
QED

Triviality le_joint_supplied_back:
  MEM i (fn_insts (FST (load_elim_function_supplied su fn))) /\
  ~MEM i.inst_opcode [PHI;ASSIGN;NOP] ==> MEM i (fn_insts fn)
Proof
  PURE_REWRITE_TAC [load_elim_function_supplied_def,LET_THM,pairTheory.UNCURRY] >>
  BETA_TAC >> strip_tac >>
  ntac 5 (qpat_x_assum `MEM i (fn_insts (FST (load_elim_one _ _ _ _ _ _)))`
    (fn th => assume_tac (MATCH_MP le_round_unchanged_opcode_origin
      (CONJ th (ASSUME ``~MEM i.inst_opcode [PHI;ASSIGN;NOP]``))))) >>
  first_assum ACCEPT_TAC
QED

Triviality le_joint_round_name:
  (FST (load_elim_one su ctx g result original fn)).fn_name = fn.fn_name
Proof
  simp[load_elim_one_def,LET_THM] >> rpt (pairarg_tac >> simp[]) >>
  simp[function_map_transform_def]
QED

Triviality le_joint_supplied_name:
  (FST (load_elim_function_supplied su fn)).fn_name = fn.fn_name
Proof
  simp[load_elim_function_supplied_def,pairTheory.ELIM_UNCURRY,le_joint_round_name]
QED

Theorem le_roots_J_fn:
  o2_ptr_ok P fn /\ ssa_form fn /\
  set (fn_ir_vars fn) SUBSET set su.irs_used_vars /\
  gn = FST (load_elim_function_supplied su fn) /\
  dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn ==>
  dalloca_roots_isolated P gn /\ untracked_copy_dst_isolated P gn
Proof
  strip_tac >> gvs[] >>
  qabbrev_tac `gn = FST (load_elim_function_supplied su fn)` >>
  `gn.fn_name = fn.fn_name` by simp[Abbr`gn`,le_joint_supplied_name] >>
  `!i. MEM i (fn_insts fn) /\ (MEM i.inst_opcode [ALLOCA;DALLOCA;PARAM] \/
    is_pointer_preserving_op i.inst_opcode) ==> MEM i (fn_insts gn)` by
    metis_tac[Abbr`gn`,le_joint_supplied_forward] >>
  `!i. MEM i (fn_insts gn) /\ MEM i.inst_opcode [ALLOCA;DALLOCA;PARAM;MCOPY;INVOKE] ==>
     MEM i (fn_insts fn)` by (simp[] >> rpt strip_tac >> irule le_joint_supplied_back >> simp[] >> qexists_tac `su` >> fs[Abbr`gn`]) >>
  `alloca_roots gn = alloca_roots fn /\ ptr_roots P gn = ptr_roots P fn` by
    (simp[ptr_roots_def,alloca_roots_def,EXTENSION] >> fs[] >> metis_tac[]) >>
  `!r. r IN ptr_roots P fn ==> pointer_derived_vars gn {r} = pointer_derived_vars fn {r}` by
    (rpt strip_tac >> irule SUBSET_ANTISYM >> conj_tac
     >- metis_tac[Abbr`gn`,load_elim_supplied_pointer_derived_subset] >>
     irule ptr_derived_least >> simp[] >>
     conj_tac >- metis_tac[pointer_derived_vars_closed,FINITE_SING] >>
     mp_tac (Q.INST [`roots` |-> `{r}`,`fn` |-> `gn`] pointer_derived_vars_roots) >> simp[SUBSET_DEF]) >>
  `fn_pv P gn = fn_pv P fn` by
    (simp[fn_pv_def,EXTENSION] >> gen_tac >> eq_tac >> strip_tac
     >- (mp_tac (Q.INST [`fn` |-> `gn`,`R` |-> `ptr_roots P fn`,`v` |-> `x`] ptr_derived_root_witness) >>
         simp[mssa_ptr_roots_finite] >> strip_tac >>
         `pointer_derived_vars fn {r} SUBSET pointer_derived_vars fn (ptr_roots P fn)` by
           (irule ptr_derived_mono >> simp[mssa_ptr_roots_finite]) >>
         fs[SUBSET_DEF] >> metis_tac[]) >>
     mp_tac (Q.INST [`fn` |-> `fn`,`R` |-> `ptr_roots P fn`,`v` |-> `x`] ptr_derived_root_witness) >>
     simp[mssa_ptr_roots_finite] >> strip_tac >>
     `pointer_derived_vars gn {r} SUBSET pointer_derived_vars gn (ptr_roots P fn)` by
       (irule ptr_derived_mono >> simp[mssa_ptr_roots_finite]) >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  conj_tac
  >- (irule dalloca_roots_isolated_inclusion >> qexistsl_tac [`fn`,`I`] >> simp[] >>
      fs[] >> metis_tac[]) >>
  irule untracked_copy_dst_isolated_inclusion >> qexists_tac `fn` >> simp[SUBSET_DEF] >>
  fs[] >> metis_tac[]
QED
