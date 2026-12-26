Theory ricfRootsMem2VarTrial
Ancestors
  ricfRootsJointTrial o2DallocaRootIsolationDefs pointerClosureInclusionScratch
  pointerClosure pointerConfinedDefs ptrDiscipline ptrStaticDiscipline o2PtrRow
  mem2varDefs mem2varProofs mem2varBlockSimHelpers mem2varSupplyIdEquiv
  venomRunIdEquiv venomInst venomExecSemantics venomWf venomFnInstsProofs
  unitShapeDefs passTransform o1ContractMakeSsaPtrOk irSupply
  memLocDefs list rich_list pred_set string lowerDloadPtrStatic

Triviality m2v_joint_raw_members:
  MEM j (fn_insts (m2v_transform_function_raw fn)) <=>
    ?i. MEM i (fn_insts fn) /\ MEM j (m2v_rewrite_inst fn i)
Proof
  simp[m2v_transform_eq_fmt,function_map_transform_def,fn_insts_def,
    MEM_fn_insts_blocks_iff,MEM_MAP, m2v_bt_instructions,MEM_FLAT,PULL_EXISTS] >>
  simp[m2v_bt_instructions,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  metis_tac[]
QED

Triviality m2v_joint_id_members:
  function_id_eq gn raw ==>
    (!j. MEM j (fn_insts gn) ==> ?k. MEM k (fn_insts raw) /\ nonalloc_id_eq j k) /\
    (!k. MEM k (fn_insts raw) ==> ?j. MEM j (fn_insts gn) /\ nonalloc_id_eq j k)
Proof
  simp[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  strip_tac >> conj_tac >> rpt strip_tac
  >- (drule_all LIST_REL_MEM_IMP >> strip_tac >>
      gvs[] >> drule_all LIST_REL_MEM_IMP >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[] >> drule_all LIST_REL_MEM_IMP_R >> metis_tac[]
QED

Triviality m2v_joint_member_pair:
  m2v_transform_function_supply s fn = SOME (gn,s') ==>
    gn.fn_name = fn.fn_name /\
    (!j. MEM j (fn_insts gn) ==>
      ?i k. MEM i (fn_insts fn) /\ MEM k (m2v_rewrite_inst fn i) /\ nonalloc_id_eq j k) /\
    (!i k. MEM i (fn_insts fn) /\ MEM k (m2v_rewrite_inst fn i) ==>
      ?j. MEM j (fn_insts gn) /\ nonalloc_id_eq j k)
Proof
  strip_tac >> drule m2v_supply_id_eq_raw >> strip_tac >>
  drule m2v_joint_id_members >> strip_tac >>
  conj_tac >-
    (drule nonalloc_id_fn_name >> simp[m2v_transform_function_raw_def,LET_THM]) >>
  metis_tac[m2v_joint_raw_members]
QED

Triviality m2v_joint_rewrite_back:
  MEM k (m2v_rewrite_inst fn i) ==>
    k = i \/
    (?ao pv. MEM (ao,pv,32) (m2v_promo_list fn) /\
      ((i.inst_opcode = MSTORE /\ ?value. i.inst_operands = [Var ao;value] /\
           k.inst_opcode = ASSIGN /\ k.inst_operands = [value] /\ k.inst_outputs = [pv]) \/
       (i.inst_opcode = MLOAD /\ i.inst_operands = [Var ao] /\
           k.inst_opcode = ASSIGN /\ k.inst_operands = [Var pv] /\
           k.inst_outputs = i.inst_outputs))) \/
    (i.inst_opcode = RETURN /\ k.inst_opcode = MSTORE)
Proof
  simp[m2v_rewrite_inst_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> strip_tac >>
  `MEM (x0,x1,x2) (m2v_promo_list fn)` by metis_tac[FIND_MEM] >>
  qpat_x_assum `MEM k _` mp_tac >> simp[m2v_promote_inst_def,LET_THM] >> rpt (CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality m2v_joint_rewrite_unchanged:
  i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE ==>
  MEM i (m2v_rewrite_inst fn i)
Proof
  simp[m2v_rewrite_inst_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_def,LET_THM] >> rpt (CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality roots_mstore_nonptr_value:
  o2_ptr_ok P fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = MSTORE /\
  i.inst_operands = [addr;Var v] ==>
  v NOTIN fn_pv P fn
Proof
  strip_tac >> strip_tac >>
  `ptr_use_o2_ok P (fn_pv P fn) i` by (fs[o2_ptr_ok_def] >> qpat_x_assum `!inst. MEM inst _ ==> _` (qspec_then `i` mp_tac) >> simp[]) >>
  fs[ptr_use_o2_ok_def,is_pointer_preserving_op_def] >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[is_pointer_preserving_op_def,ptr_addr_only_def,mem_write_ops_def,mem_read_ops_def] >>
  Cases_on `addr = Var v` >> simp[]
QED

(* The next two are local in mem2varProofs; copied verbatim. *)
Triviality m2v_promo_foldl_pvar_fresh:
  !xs dfg ctr0 promos0 fresh0.
    (!ao pvar sz. MEM (ao,pvar,sz) promos0 ==> ?c. pvar = m2v_fresh_var ao c) ==>
    !ao pvar sz. MEM (ao,pvar,sz)
      (FST (SND (FOLDL (m2v_scan_step dfg) (ctr0,promos0,fresh0) xs))) ==>
    ?c. pvar = m2v_fresh_var ao c
Proof
  Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `m2v_scan_step dfg (ctr0,promos0,fresh0) h` >>
  Cases_on `r` >> simp[] >>
  first_x_assum (qspecl_then [`dfg`,`q`,`q'`,`r''`] mp_tac) >>
  (impl_tac >- (gvs[m2v_scan_step_def, AllCaseEqs()] >> metis_tac[])) >>
  simp[]
QED

Triviality m2v_promo_list_pvar_is_fresh:
  !fn ao pvar sz.
    MEM (ao,pvar,sz) (m2v_promo_list fn) ==> ?c. pvar = m2v_fresh_var ao c
Proof
  rpt strip_tac >> fs[m2v_promo_list_def, m2v_scan_def] >>
  irule m2v_promo_foldl_pvar_fresh >>
  goal_assum (drule_at Any) >> simp[]
QED

Triviality m2v_promo_nonptr:
  EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn) /\
  MEM (ao,pv,sz) (m2v_promo_list fn) ==>
  pv NOTIN fn_pv P fn
Proof
  strip_tac >> drule m2v_promo_list_pvar_is_fresh >> strip_tac >>
  `isPREFIX "alloca_" pv` by simp[m2v_fresh_var_def] >>
  mp_tac (Q.INST [`P` |-> `P`,`f` |-> `fn`] fn_pv_ir_vars) >> gvs[EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Theorem roots_J_same_pointer_edges:
  gn.fn_name = fn.fn_name /\
  (!i. MEM i (fn_insts fn) /\
       (MEM i.inst_opcode [ALLOCA;DALLOCA;PARAM] \/
        is_pointer_preserving_op i.inst_opcode) ==>
       ?j. MEM j (fn_insts gn) /\ nonalloc_id_eq j i) /\
  (!j. MEM j (fn_insts gn) /\
       (MEM j.inst_opcode [ALLOCA;DALLOCA;PARAM;MCOPY;INVOKE] \/
        is_pointer_preserving_op j.inst_opcode /\
        ?u. MEM (Var u) j.inst_operands /\ u IN fn_pv P fn) ==>
       ?i. MEM i (fn_insts fn) /\ nonalloc_id_eq j i) /\
  dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn ==>
  dalloca_roots_isolated P gn /\ untracked_copy_dst_isolated P gn
Proof
  strip_tac >>
  `alloca_roots gn = alloca_roots fn /\ ptr_roots P gn = ptr_roots P fn` by
    (fs[nonalloc_id_eq_def] >>
     conj_tac >- (simp[alloca_roots_def,EXTENSION] >> metis_tac[inst_output_def]) >>
     simp[ptr_roots_def,alloca_roots_def,EXTENSION] >>
     metis_tac[inst_output_def]) >>
  `!rs. FINITE rs /\ rs SUBSET ptr_roots P fn ==>
     pointer_derived_vars gn rs = pointer_derived_vars fn rs` by
    (rpt strip_tac >>
     `pointer_derived_vars fn rs SUBSET fn_pv P fn` by
       (simp[fn_pv_def] >> irule ptr_derived_mono >> simp[mssa_ptr_roots_finite]) >>
     simp[EXTENSION] >> gen_tac >> eq_tac >> strip_tac
     >- (mp_tac (Q.SPECL [`fn`,`gn`,`rs:string set`,`rs:string set`,`I:string -> string`] ptr_derived_edge_map) >>
         simp[] >> impl_tac
         >- (conj_tac >- metis_tac[pointer_derived_vars_roots,SUBSET_DEF] >>
             rpt strip_tac >> irule pointer_derived_vars_closed >> simp[] >>
             fs[nonalloc_id_eq_def,SUBSET_DEF] >> metis_tac[]) >>
         simp[]) >>
     mp_tac (Q.SPECL [`gn`,`fn`,`rs:string set`,`rs:string set`,`I:string -> string`] ptr_derived_edge_map) >>
     simp[] >> impl_tac
     >- (conj_tac >- metis_tac[pointer_derived_vars_roots,SUBSET_DEF] >>
         rpt strip_tac >> irule pointer_derived_vars_closed >> simp[] >>
         fs[nonalloc_id_eq_def] >> metis_tac[]) >>
     simp[]) >>
  `fn_pv P gn = fn_pv P fn` by metis_tac[fn_pv_def,mssa_ptr_roots_finite,SUBSET_REFL] >>
  `!r. r IN ptr_roots P fn ==> pointer_derived_vars gn {r} = pointer_derived_vars fn {r}` by metis_tac[FINITE_SING,SUBSET_DEF,IN_SING] >>
  fs[nonalloc_id_eq_def] >> conj_tac
  >- (irule dalloca_roots_isolated_inclusion >> qexistsl_tac [`fn`,`I`] >> simp[] >>
      conj_tac
      >- (rpt strip_tac >> qpat_x_assum `!j. _ ==> ?i. _` (qspec_then `ci` mp_tac) >>
          simp[] >> strip_tac >> qexistsl_tac [`i`,`nm`,`args`,`k`] >> fs[decode_invoke_def]) >>
      conj_tac >-
        (rpt strip_tac >> qpat_x_assum `!j. _ ==> ?i. _` (qspec_then `da` mp_tac) >>
         simp[] >> strip_tac >> qexists_tac `i` >> fs[inst_output_def]) >>
      metis_tac[]) >>
  irule untracked_copy_dst_isolated_inclusion >> qexists_tac `fn` >> simp[SUBSET_DEF] >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!j. _ ==> ?i. _` (qspec_then `j` mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `i` >> fs[]) >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!j. _ ==> ?i. _` (qspec_then `j` mp_tac) >>
      simp[] >> strip_tac >> qexistsl_tac [`i`,`dst`,`src`,`sz`] >> fs[]) >>
  rpt strip_tac >>
  qpat_x_assum `!r. _ ==> pointer_derived_vars gn _ = _`
    (drule_then (fn th => fs[th]))
QED

Theorem m2v_roots_J_fn:
  o2_ptr_ok P fn /\
  EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn) /\
  m2v_transform_function_supply s fn = SOME (gn,s') /\
  dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn ==>
  dalloca_roots_isolated P gn /\ untracked_copy_dst_isolated P gn
Proof
  strip_tac >> drule m2v_joint_member_pair >> strip_tac >>
  `!ao pv sz. MEM (ao,pv,sz) (m2v_promo_list fn) ==> pv NOTIN fn_pv P fn` by
    metis_tac[m2v_promo_nonptr] >>
  irule roots_J_same_pointer_edges >> qexists_tac `fn` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE` by
        (Cases_on `i.inst_opcode` >> gvs[is_pointer_preserving_op_def]) >>
      drule m2v_joint_rewrite_unchanged >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  drule m2v_joint_rewrite_back >> strip_tac
  >- (qexists_tac `i` >> gvs[]) >>
  gvs[nonalloc_id_eq_def,is_pointer_preserving_op_def] >>
  metis_tac[roots_mstore_nonptr_value]
QED
