Theory functionInlinerSiteTaintTransfer
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteShape functionInlinerSiteRel functionInlinerWf functionInlinerDefs
  o1LowerDloadShared o1LowerDloadRelocationKernel frameRelocationCopyTaint
  ptrDiscipline callLayoutDefs venomInst venomWf venomExecSemantics
  arithmetic combin finite_map list pred_set

Triviality inl_paired_range_taint:
  inl_reach_mem_taint lo sites dyn tn tt /\
  (!a b a'. inl_memory_demand sites dyn lo {} a b /\
            inl_memory_demand sites dyn lo {} a' b ==> a = a') /\
  (!j. j < z ==> inl_memory_demand sites dyn lo {} (b+j) (c+j)) ==>
  inl_reach_mem_taint lo sites dyn
    (tn with t_mem := tn.t_mem UNION range_bytes [(b,z)])
    (tt with t_mem := tt.t_mem UNION range_bytes [(c,z)])
Proof
  simp[inl_reach_mem_taint_demand, demand_taint_def, range_bytes_def] >>
  rpt strip_tac >- metis_tac[] >>
  rename1 `inl_memory_demand sites dyn lo {} a dst` >>
  `dst - c < z /\ c + (dst - c) = dst` by decide_tac >>
  `a = b + (dst - c)` by metis_tac[] >> decide_tac
QED

Triviality inline_one_site_return_buffer_layout:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  param_layout_ok caller /\ param_layout_ok callee /\
  (!call args. MEM call (fn_insts caller) /\ call.inst_id = site /\
    call.inst_opcode = INVOKE /\ call.inst_operands = Label callee.fn_name::args ==>
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <=
      LENGTH (rotate_invoke_ops call.inst_operands)) ==>
  out.fn_call_abi = caller.fn_call_abi /\ fn_user_param_insts out = fn_user_param_insts caller
Proof
  strip_tac >> conj_tac
  >- (drule inline_one_site_cases >> strip_tac >>
      qpat_x_assum `inline_call_site _ _ _ _ _ _ _ = _` mp_tac >>
      simp[inline_call_site_def, fix_inline_phis_def, AllCaseEqs(), pairTheory.UNCURRY] >>
      rpt strip_tac >> gvs[fix_inline_phis_def]) >>
  `!xs. FILTER (\i. i.inst_opcode = PARAM)
        (FILTER (\i. is_param_opcode i.inst_opcode) xs) = FILTER (\i. i.inst_opcode = PARAM) xs` by
    (Induct >> simp[] >> rw[is_param_opcode_def] >> gvs[is_param_opcode_def]) >>
  drule_all inline_one_site_param_layout >> strip_tac >>
  simp[fn_user_param_insts_def] >> metis_tac[]
QED

Theorem inl_reach_retained_invoke_entry_taint:
  inl_reach_mem_taint lo sites dyn tn tt /\
  ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s t /\
  i.inst_opcode = INVOKE /\ j.inst_opcode = INVOKE /\
  i.inst_operands = Label name::args /\
  j.inst_operands = Label name::MAP (inl_map_operand ren) args /\
  (dst = callee \/
   ?cloned site ist ist'.
     inline_one_site callee cloned site ist = SOME (dst,ist') /\
     param_layout_ok callee /\ param_layout_ok cloned /\
     (!call ops. MEM call (fn_insts callee) /\ call.inst_id = site /\
       call.inst_opcode = INVOKE /\ call.inst_operands = Label cloned.fn_name::ops ==>
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts cloned)) <=
         LENGTH (rotate_invoke_ops call.inst_operands))) /\
  (!op. MEM op args ==>
    inl_reach_prov sites dyn (op_prov H op) (op_prov G op)
      (op_prov TG (inl_map_operand ren op))) ==>
  invoke_memory_return_buffer_operand dst j =
    OPTION_MAP (inl_map_operand ren) (invoke_memory_return_buffer_operand callee i) /\
  inl_reach_mem_taint lo sites dyn
    (callee_entry_taint retaint G tn callee i) (callee_entry_taint retaint TG tt dst j)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `dst.fn_call_abi = callee.fn_call_abi /\
   fn_user_param_insts dst = fn_user_param_insts callee` by
    metis_tac[inline_one_site_return_buffer_layout] >>
  qpat_x_assum `dst = callee \/ _` kall_tac >>
  `invoke_memory_return_buffer_operand dst j =
   OPTION_MAP (inl_map_operand ren) (invoke_memory_return_buffer_operand callee i)` by
    (Cases_on `args` >> rw[invoke_memory_return_buffer_operand_def]) >>
  Cases_on `retaint` >> simp[callee_entry_taint_def]
  >- (Cases_on `invoke_memory_return_buffer_operand callee i` >> fs[]
      >- fs[inl_reach_mem_taint_demand] >>
      rename1 `invoke_memory_return_buffer_operand callee i = SOME buf` >>
      `MEM buf args` by
        (Cases_on `args` >> gvs[invoke_memory_return_buffer_operand_def, AllCaseEqs()]) >>
      `inl_reach_prov sites dyn (op_prov H buf) (op_prov G buf)
         (op_prov TG (inl_map_operand ren buf))` by metis_tac[] >>
      Cases_on `op_prov G buf` >> fs[inl_reach_prov_def]
      >- fs[inl_reach_mem_taint_demand] >>
      PairCases_on `x` >> fs[] >>
      rename1 `op_prov G buf = SOME (b,z)` >>
      `inl_reach_mem_taint lo sites dyn
        (tn with t_mem := tn.t_mem UNION range_bytes [(b,z)])
        (tt with t_mem := tt.t_mem UNION range_bytes [(c,z)])`
        suffices_by simp[inl_reach_mem_taint_def] >>
      irule inl_paired_range_taint >> simp[] >> conj_tac
      >- metis_tac[inl_empty_mask_injective] >>
      qx_gen_tac `offset` >> strip_tac >>
      namedCases_on `op_prov H buf` ["", "id"] >> fs[]
      >- (fs[inl_memory_demand_def] >> disj2_tac >> disj2_tac >>
          qexistsl_tac [`b`, `c`, `z`, `offset`] >> simp[ADD_COMM]) >>
      fs[inl_memory_demand_def] >> disj2_tac >> disj1_tac >>
      qexistsl_tac [`id`, `b`, `c`, `z`, `offset`] >> simp[ADD_COMM]) >>
  fs[inl_reach_mem_taint_demand]
QED

Triviality inl_source_mem_taint_extension:
  tn.t_mem SUBSET mask ==>
  (inl_R lo D tn sites dyn ids frames target ==>
   inl_R lo D (tn with t_mem := mask) sites dyn ids frames target) /\
  (inl_reach_mem_taint lo sites dyn tn tt ==>
   inl_reach_mem_taint lo sites dyn (tn with t_mem := mask) tt)
Proof
  strip_tac >> conj_tac
  >- (simp[inl_R_def, LET_THM, inl_site_memory_agree_def, ld_shared_agree_def] >>
      metis_tac[ld_memory_agree_mono, SUBSET_DEF]) >>
  simp[inl_reach_mem_taint_def] >> metis_tac[SUBSET_DEF]
QED

Triviality inl_R_memory_with_vars:
  inl_R lo D (tn with <|t_mem := mask; t_var := tv|>) sites dyn ids frames target <=>
  inl_R lo D (tn with t_mem := mask) sites dyn ids frames target
Proof
  simp[inl_R_def, LET_THM, ld_shared_agree_def]
QED

Theorem inl_source_mem_taint_mono:
  (tn.t_mem SUBSET mask ==>
   (inl_R lo D tn sites dyn ids frames target ==>
    inl_R lo D (tn with t_mem := mask) sites dyn ids frames target) /\
   (inl_reach_mem_taint lo sites dyn tn tt ==>
    inl_reach_mem_taint lo sites dyn (tn with t_mem := mask) tt)) /\
  (inl_R lo D tn sites dyn ids frames target /\ inl_reach_mem_taint lo sites dyn tn tt ==>
   inl_R lo D (callee_entry_taint retaint G tn callee callinst) sites dyn ids frames target /\
   inl_reach_mem_taint lo sites dyn (callee_entry_taint retaint G tn callee callinst) tt) /\
  (inl_R lo D (tn with t_var := saved.cf_tvar) sites dyn ids frames target <=>
   inl_R lo D tn sites dyn ids frames target) /\
  (inl_reach_mem_taint lo sites dyn (tn with t_var := saved.cf_tvar) tt <=>
   inl_reach_mem_taint lo sites dyn tn tt)
Proof
  simp[inl_R_var_taint] >> conj_tac >- metis_tac[inl_source_mem_taint_extension] >>
  conj_tac >- (
    strip_tac >>
    Cases_on `retaint` >> simp[callee_entry_taint_def, inl_R_memory_with_vars]
    >- (qmatch_goalsub_abbrev_tac `tn with t_mem := mask` >>
        `tn.t_mem SUBSET mask` by
          (Cases_on `invoke_memory_return_buffer_operand callee callinst` >> simp[Abbr `mask`] >>
           Cases_on `op_prov G x` >> simp[]) >>
        `inl_R lo D (tn with t_mem := mask) sites dyn ids frames target /\
          inl_reach_mem_taint lo sites dyn (tn with t_mem := mask) tt` by
          metis_tac[inl_source_mem_taint_extension] >>
        fs[inl_reach_mem_taint_demand]) >>
    fs[inl_R_var_taint, inl_reach_mem_taint_demand]) >>
  simp[inl_reach_mem_taint_demand]
QED

Theorem inl_reach_alloca_retaint:
  inl_reach_mem_taint lo sites dyn tn tt /\
  ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn sp tp /\
  FLOOKUP sites id = SOME (b,c,z) /\
  i.inst_opcode = ALLOCA /\ j.inst_opcode = ALLOCA /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) ==>
  inl_reach_mem_taint lo sites dyn
    (alloca_retaint retaint i sp tn) (alloca_retaint retaint j tp tt)
Proof
  Cases_on `retaint` >> simp[alloca_retaint_def] >> strip_tac >>
  irule inl_paired_range_taint >> simp[] >> conj_tac
  >- metis_tac[inl_empty_mask_injective] >>
  simp[inl_memory_demand_def] >> qx_gen_tac `offset` >> strip_tac >>
  disj2_tac >> disj1_tac >>
  qexistsl_tac [`id`, `b`, `c`, `z`, `offset`] >> simp[ADD_COMM]
QED
