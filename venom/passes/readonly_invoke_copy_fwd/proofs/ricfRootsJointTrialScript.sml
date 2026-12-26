Theory ricfRootsJointTrial
Ancestors
  o2DallocaRootIsolationDefs o1PassContract venomPassDispatcher fcgDefs fcgBridge
  venomInst venomExecSemantics ptrDiscipline pointerConfinedDefs list pred_set
  o2SccpPtr o2PtrRowBase sccpWeakSsa sccpDefs dfAnalyzeDefs passSharedDefs
  pointerClosureInclusionScratch pointerClosure venomWf

Theorem dalloca_roots_isolated_inclusion:
  dalloca_roots_isolated P fn /\
  (!da rd. MEM da (fn_insts gn) /\ da.inst_opcode = DALLOCA /\
           inst_output da = SOME rd ==>
    ?old. MEM old (fn_insts fn) /\ old.inst_opcode = DALLOCA /\
          inst_output old = SOME (orig rd)) /\
  (!r. r IN ptr_roots P gn ==> orig r IN ptr_roots P fn) /\
  (!da rd r. MEM da (fn_insts gn) /\ da.inst_opcode = DALLOCA /\
     inst_output da = SOME rd /\ r IN ptr_roots P gn /\ rd <> r ==>
     orig rd <> orig r) /\
  (!r v. r IN ptr_roots P gn /\ v IN pointer_derived_vars gn {r} ==>
     orig v IN pointer_derived_vars fn {orig r}) /\
  (!ci nm args k v. MEM ci (fn_insts gn) /\ ci.inst_opcode = INVOKE /\
     decode_invoke ci = SOME (nm,args) /\ k < LENGTH args /\ k IN P nm /\
     EL k args = Var v ==>
     ?old nm0 args0 k0. MEM old (fn_insts fn) /\ old.inst_opcode = INVOKE /\
       decode_invoke old = SOME (nm0,args0) /\ k0 < LENGTH args0 /\
       k0 IN P nm0 /\ EL k0 args0 = Var (orig v)) ==>
  dalloca_roots_isolated P gn
Proof
  strip_tac >> simp[dalloca_roots_isolated_def,dalloca_root_isolated_def] >>
  rpt strip_tac >>
  `rd IN ptr_roots P gn` by (simp[ptr_roots_def] >> metis_tac[]) >>
  qpat_x_assum `!da rd. _ ==> ?old. _`
    (qspecl_then [`da`,`rd`] mp_tac) >> asm_rewrite_tac[] >>
  disch_then strip_assume_tac >>
  rename1 `inst_output old = SOME (orig rd)` >>
  qpat_x_assum `dalloca_roots_isolated P fn`
    (mp_tac o Q.SPEC `old` o REWRITE_RULE [dalloca_roots_isolated_def,dalloca_root_isolated_def]) >>
  asm_rewrite_tac[] >> disch_then strip_assume_tac
  >- (qpat_x_assum `!rd' r' v'. _ ==> v' NOTIN _`
        (qspecl_then [`orig rd`,`orig r`,`orig v`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  qpat_x_assum `!ci nm args k v. _ ==> ?old nm0 args0 k0. _`
    (qspecl_then [`call_inst`,`nm`,`args`,`k`,`v`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then strip_assume_tac >>
  rename1 `decode_invoke ci0 = SOME (nm0,args0)` >>
  qpat_x_assum `!ci nm args k v rd. _ ==> _`
    (qspecl_then [`ci0`,`nm0`,`args0`,`k0`,`orig v`,`orig rd`] mp_tac) >>
  simp[] >> metis_tac[]
QED

val ctx_named = ``\C (fn:ir_function).
  C.ctx_entry = SOME fn.fn_name \/
  ?g i nm ops. MEM g C.ctx_functions /\ MEM i (fn_insts g) /\
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\ nm = fn.fn_name``

val roots_J = ``\P C fn. ^ctx_named C fn ==>
  dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn``

Triviality roots_stage_input:
  ctx_pass_stage rpolicy pass view C C' /\ MEM g C'.ctx_functions ==>
  ?fn observed s out. MEM fn C.ctx_functions /\
    fn_pass_step rpolicy pass observed s fn out /\ out.fpo_function = g /\
    g.fn_name = fn.fn_name
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> disch_then (strip_assume_tac o BETA_RULE) >>
  metis_tac[fn_pass_step_def]
QED

Triviality roots_step_invoke_target:
  fn_pass_step rpolicy pass observed s fn out /\
  MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (nm,ops) ==>
  ?i' ops'. MEM i' (fn_insts fn) /\ i'.inst_opcode = INVOKE /\
            decode_invoke i' = SOME (nm,ops')
Proof
  simp[fn_pass_step_def,introduces_no_invoke_edges_def,fcg_scan_function_def,
    EVERY_MEM,mem_get_invoke_targets,decode_invoke_def,AllCaseEqs()] >>
  metis_tac[]
QED

Theorem roots_isolated_ctx_lift:
  ctx_pass_stage rpolicy pass view C C' /\
    (!observed s fn out. fn_pass_step rpolicy pass observed s fn out /\
       MEM fn C.ctx_functions /\ ^ctx_named C fn /\ H C fn /\
       dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn ==>
       dalloca_roots_isolated P out.fpo_function /\
       untracked_copy_dst_isolated P out.fpo_function) /\
    EVERY (H C) C.ctx_functions /\
    EVERY (^roots_J P C) C.ctx_functions ==>
    EVERY (^roots_J P C') C'.ctx_functions
Proof
  simp[EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
  rename1 `MEM gn C'.ctx_functions` >> disch_then assume_tac >>
  `?fn observed s out. MEM fn C.ctx_functions /\
    fn_pass_step rpolicy pass observed s fn out /\ out.fpo_function = gn /\
    gn.fn_name = fn.fn_name` by metis_tac[roots_stage_input] >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `^ctx_named C fn` by
    (qpat_x_assum `C'.ctx_entry = SOME _ \/ _` strip_assume_tac >>
     simp[] >- metis_tac[] >>
     disj2_tac >>
     `?f obs st res. MEM f C.ctx_functions /\
       fn_pass_step rpolicy pass obs st f res /\ res.fpo_function = g /\
       g.fn_name = f.fn_name` by (drule_all roots_stage_input >> simp[]) >>
     `?i' ops'. MEM i' (fn_insts f) /\ i'.inst_opcode = INVOKE /\
       decode_invoke i' = SOME (gn.fn_name,ops')` by (mp_tac (Q.INST [`fn` |-> `f`,`observed` |-> `obs`,`s` |-> `st`,
          `out` |-> `res`,`i` |-> `i`,`nm` |-> `gn.fn_name`,`ops` |-> `ops`,
          `rpolicy` |-> `rpolicy`,`pass` |-> `pass`] roots_step_invoke_target) >> simp[]) >>
     metis_tac[]) >>
  metis_tac[]
QED


Triviality sccp_joint_image:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME gn /\ MEM j (fn_insts gn) /\
  j.inst_opcode <> JMP /\ j.inst_opcode <> NOP ==>
  ?i subst. MEM i (fn_insts fn) /\
    j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
    j.inst_operands = MAP subst i.inst_operands /\
    (!op v. subst op = Var v ==> op = Var v) /\
    (!op l. subst op = Label l <=> op = Label l) /\
    (!v. v IN fn_pv P fn /\ v IN fn_obs fn ==> subst (Var v) = Var v)
Proof
  strip_tac >> drule sccp_inst_images_both >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`,`inst` |-> `i`,`bb` |-> `bb`,`idx` |-> `idx`] sccp_rewrite_form) >>
  simp[] >> strip_tac >>
  gvs[mk_nop_inst_def]
  >- (qexistsl_tac [`i`,`I`] >> simp[]) >>
  qexistsl_tac [`i`,`const_subst_op (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals`] >>
  simp[const_subst_var_preimage,const_subst_op_def] >> conj_tac
  >- (Cases >> simp[const_subst_op_def] >> CASE_TAC >> simp[]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`lbl` |-> `bb.bb_label`,`idx` |-> `idx`,`v` |-> `v`] sccp_observed_pointer_not_constant) >> simp[] >> strip_tac >> gvs[]
QED

Triviality sccp_joint_derived:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME gn /\ FINITE rs ==>
  pointer_derived_vars gn rs SUBSET pointer_derived_vars fn rs
Proof
  strip_tac >> simp[SUBSET_DEF] >>
  mp_tac (Q.SPECL [`fn`,`gn`,`rs:string set`,`rs:string set`,`I:string -> string`] ptr_derived_edge_map) >>
  simp[] >> impl_tac
  >- (conj_tac >- metis_tac[pointer_derived_vars_roots,SUBSET_DEF] >>
      rpt strip_tac >>
      `inst.inst_opcode <> JMP /\ inst.inst_opcode <> NOP` by
        (Cases_on `inst.inst_opcode` >> fs[is_pointer_preserving_op_def]) >>
      drule_all sccp_joint_image >> strip_tac >>
      irule pointer_derived_vars_closed >> simp[] >>
      qexistsl_tac [`i`,`u`] >> simp[] >> fs[MEM_MAP] >> metis_tac[]) >>
  simp[]
QED

Triviality sccp_joint_invoke_back:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME gn /\ MEM j (fn_insts gn) /\ j.inst_opcode = INVOKE /\
  decode_invoke j = SOME (nm,args) ==>
  ?i args0 subst. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    decode_invoke i = SOME (nm,args0) /\ args = MAP subst args0 /\
    (!op v. subst op = Var v ==> op = Var v)
Proof
  strip_tac >>
  `j.inst_opcode <> JMP /\ j.inst_opcode <> NOP` by simp[] >>
  drule_all sccp_joint_image >> strip_tac >>
  fs[decode_invoke_def,AllCaseEqs()] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  gvs[] >> qexistsl_tac [`i`,`t`,`subst`] >> simp[]
QED

Triviality sccp_joint_copy_back:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\
  wf_ssa fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME gn /\ MEM j (fn_insts gn) /\ j.inst_opcode = MCOPY /\
  j.inst_operands = [dst;src;sz] ==>
  ?i d s z. MEM i (fn_insts fn) /\ i.inst_opcode = MCOPY /\
    i.inst_operands = [d;s;z] /\
    (!v. dst = Var v ==> d = Var v) /\ (!v. src = Var v ==> s = Var v) /\
    ((?v. src = Var v /\ v IN fn_pv P gn) <=> (?v. s = Var v /\ v IN fn_pv P fn))
Proof
  strip_tac >>
  `j.inst_opcode <> JMP /\ j.inst_opcode <> NOP` by simp[] >>
  drule_all sccp_joint_image >> strip_tac >>
  Cases_on `i.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[] >>
  rename1 `i.inst_operands = [d0;s0;z0]` >>
  qexistsl_tac [`i`,`d0`,`s0`,`z0`] >> simp[] >>
  `pv_obs_agree P fn gn` by metis_tac[sccp_ptr_carry] >>
  fs[pv_obs_agree_def] >> eq_tac >> strip_tac
  >- (`v IN fn_obs gn` by (simp[IN_DEF] >> irule (cj 1 fn_obs_rules) >> qexists_tac `j` >> simp[]) >>
      metis_tac[]) >>
  `v IN fn_obs fn` by (simp[IN_DEF] >> irule (cj 1 fn_obs_rules) >> qexists_tac `i` >> simp[]) >>
  `subst (Var v) = Var v` by metis_tac[] >> gvs[] >>
  `v IN fn_obs gn` by (simp[IN_DEF] >> irule (cj 1 fn_obs_rules) >> qexists_tac `j` >> simp[]) >>
  metis_tac[]
QED

Theorem untracked_copy_dst_isolated_inclusion:
  untracked_copy_dst_isolated P fn /\
  ptr_roots P gn SUBSET ptr_roots P fn /\
  (ptr_roots P gn INTER alloca_roots fn) SUBSET alloca_roots gn /\
  (!r v. r IN ptr_roots P gn /\ v IN pointer_derived_vars gn {r} ==>
     v IN pointer_derived_vars fn {r}) /\
  (!j dst src sz. MEM j (fn_insts gn) /\ j.inst_opcode = MCOPY /\
     j.inst_operands = [dst;src;sz] ==>
     ?i d s z. MEM i (fn_insts fn) /\ i.inst_opcode = MCOPY /\
       i.inst_operands = [d;s;z] /\
       (!v. dst = Var v ==> d = Var v) /\ (!v. src = Var v ==> s = Var v) /\
       ((?v. src = Var v /\ v IN fn_pv P gn) <=> (?v. s = Var v /\ v IN fn_pv P fn))) /\
  (!j v. MEM j (fn_insts gn) /\ j.inst_opcode = INVOKE /\ MEM (Var v) j.inst_operands ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\ MEM (Var v) i.inst_operands) ==>
  untracked_copy_dst_isolated P gn
Proof
  strip_tac >> simp[untracked_copy_dst_isolated_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j dst src sz. _ ==> ?i d s z. _`
    (fn th => drule_all (Q.SPECL [`inst`,`Var d`,`src`,`sz`] th)) >>
  disch_then strip_assume_tac >>
  `r IN ptr_roots P fn /\ d IN pointer_derived_vars fn {r}` by metis_tac[SUBSET_DEF] >>
  `!v. v IN pointer_derived_vars gn {r} ==> v IN pointer_derived_vars fn {r}` by metis_tac[] >>
  qpat_x_assum `untracked_copy_dst_isolated P fn`
    (mp_tac o Q.SPECL [`i`,`d`,`s`,`z`,`r`] o REWRITE_RULE [untracked_copy_dst_isolated_def]) >>
  impl_tac >- metis_tac[] >>
  strip_tac >> conj_tac >- (fs[SUBSET_DEF]) >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!j v. _ ==> ?i. _`
        (fn th => drule_all (Q.SPECL [`ci`,`u`] th)) >>
      disch_then strip_assume_tac >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!j dst src sz. _ ==> ?i d s z. _`
    (fn th => drule_all (Q.SPECL [`ci`,`d2`,`s2`,`z2`] th)) >>
  disch_then strip_assume_tac >> metis_tac[]
QED

Theorem sccp_roots_J_fn:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ o2_ptr_ok P fn /\
  sccp_function fn = SOME gn /\ dalloca_roots_isolated P fn /\
  untracked_copy_dst_isolated P fn ==>
  dalloca_roots_isolated P gn /\ untracked_copy_dst_isolated P gn
Proof
  strip_tac >>
  `ptr_defs_ok P fn` by metis_tac[wf_ssa_def,ssa_form_implies_ptr_defs_ok] >>
  drule_all sccp_ptr_roots >> drule_all sccp_alloca_roots >> strip_tac >> strip_tac >>
  `!r v. v IN pointer_derived_vars gn {r} ==> v IN pointer_derived_vars fn {r}` by
     metis_tac[sccp_joint_derived,FINITE_SING,SUBSET_DEF] >>
  conj_tac
  >- (irule dalloca_roots_isolated_inclusion >> qexistsl_tac [`fn`,`I`] >> simp[] >>
      conj_tac
      >- (rpt strip_tac >> drule_all sccp_joint_invoke_back >> strip_tac >>
          qexistsl_tac [`i`,`nm`,`args0`,`k`] >> gvs[EL_MAP] >> metis_tac[]) >>
      rpt strip_tac >> `da.inst_opcode <> JMP /\ da.inst_opcode <> NOP` by simp[] >>
      drule_all sccp_joint_image >> strip_tac >>
      qexists_tac `i` >> fs[inst_output_def]) >>
  irule untracked_copy_dst_isolated_inclusion >> qexists_tac `fn` >> simp[SUBSET_DEF] >>
  conj_tac
  >- (rpt strip_tac >> `j.inst_opcode <> JMP /\ j.inst_opcode <> NOP` by simp[] >>
      drule_all sccp_joint_image >> strip_tac >> fs[MEM_MAP] >> metis_tac[]) >>
  rpt strip_tac >> drule_all sccp_joint_copy_back >> simp[]
QED
