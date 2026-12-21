(* Scratch proof of the shared input analysis lemma. *)
Theory ricfDallocaSingletonTrial
Ancestors
  o2PtrRow lowerDloadPtrClosure pointerClosure ptrDiscipline pointerConfinedDefs
  concretizePtrBPOrigins concretizeAnalysisRoots concretizeAnalysisScanCoverage concretizeAnalysisScan
  loadElimRootDominance basePtrDefs basePtrProofs basePtrConvergence
  basePtrConvergenceOrder basePtrConvergenceOrbit bpJoinSSAOrbit
  venomTransformStructureProps venomWfProps venomWf venomFnInstsProofs
  fmpStepStructural venomInst cfgDefs dfgDefs pred_set list finite_map

Definition dalloca_roots_isolated_def:
dalloca_roots_isolated P fn <=>
    (!da rd r v.
       MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\
       inst_output da = SOME rd /\ r IN ptr_roots P fn /\ r <> rd /\
       v IN pointer_derived_vars fn {rd} ==>
       v NOTIN pointer_derived_vars fn {r}) /\
    (!call_inst nm args k v rd da.
       MEM call_inst (fn_insts fn) /\ call_inst.inst_opcode = INVOKE /\
       decode_invoke call_inst = SOME (nm,args) /\ k < LENGTH args /\ k IN P nm /\
       EL k args = Var v /\
       MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\
       inst_output da = SOME rd ==>
       v NOTIN pointer_derived_vars fn {rd})
End

Triviality dalloca_bp_origins_block:
  !is bp. ptr_bp_origins fn bp /\ EVERY (\i. MEM i (fn_insts fn)) is ==>
           ptr_bp_origins fn (SND (bp_process_block bp is))
Proof
  Induct >> simp[bp_process_block_def] >> rpt strip_tac >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  `ptr_bp_origins fn r1` by metis_tac[ptr_bp_handle_origins,pairTheory.SND] >>
  first_x_assum drule >> simp[]
QED

Triviality dalloca_bp_analyze_origin:
  MEM (Ptr (Allocation aid) off) (bp_get_ptrs (bp_analyze cfg fn) w) ==>
  w IN pointer_derived_vars fn (ptr_bp_alloc_roots fn aid)
Proof
  strip_tac >>
  `ptr_bp_origins fn (bp_analyze cfg fn)` by
    (irule bp_analyze_invariant_general >> simp[ptr_bp_origins_empty] >>
     rpt strip_tac >> rewrite_tac[bp_one_pass_scan] >>
     irule dalloca_bp_origins_block >> simp[EVERY_MEM] >>
     metis_tac[bp_scan_insts_member]) >>
  fs[ptr_bp_origins_def] >> metis_tac[]
QED

Triviality dalloca_bp_listed_root:
  o2_ptr_ok P fn /\
  MEM (Ptr (Allocation aid) off) (bp_get_ptrs (bp_analyze cfg fn) w) ==>
  ?i r. MEM i (fn_insts fn) /\
        (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA) /\
        i.inst_id = aid /\ inst_output i = SOME r /\ r IN ptr_roots P fn /\
        w IN pointer_derived_vars fn {r}
Proof
  strip_tac >> drule_all dalloca_bp_analyze_origin >> strip_tac >>
  `?r. r IN ptr_bp_alloc_roots fn aid /\ w IN pointer_derived_vars fn {r}` by
    metis_tac[ptr_derived_root_witness,ptr_bp_alloc_roots_finite] >>
  fs[ptr_bp_alloc_roots_def] >>
  `inst.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
  gvs[] >>
  qexistsl_tac [`inst`,`r`] >> simp[ptr_roots_def,alloca_roots_def] >> metis_tac[]
QED

Triviality dalloca_singleton_global:
  r IN ptr_roots P fn /\ w IN pointer_derived_vars fn {r} ==>
  w IN fn_pv P fn
Proof
  strip_tac >> simp[fn_pv_def] >>
  `pointer_derived_vars fn {r} SUBSET pointer_derived_vars fn (ptr_roots P fn)` by
    (irule pointer_derived_vars_mono >> simp[ptr_roots_finite]) >>
  fs[SUBSET_DEF]
QED

Triviality dalloca_bp_nonptr_empty:
  o2_ptr_ok P fn /\ v NOTIN fn_pv P fn ==>
  bp_get_ptrs (bp_analyze cfg fn) v = []
Proof
  strip_tac >> Cases_on `bp_get_ptrs (bp_analyze cfg fn) v` >> simp[] >>
  Cases_on `h` >> rename1 `Ptr alloc off :: _` >> Cases_on `alloc` >> gvs[] >>
  rename1 `bp_get_ptrs _ v = Ptr (Allocation aid) off :: _` >>
  `MEM (Ptr (Allocation aid) off) (bp_get_ptrs (bp_analyze cfg fn) v)` by simp[] >>
  drule_all dalloca_bp_listed_root >> strip_tac >>
  metis_tac[dalloca_singleton_global]
QED

Triviality dalloca_affine_nonptr:
  o2_ptr_ok P fn /\ MEM i (fn_insts fn) /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_operands = [op1;op2] ==>
  (~(?x y. op1 = Var x /\ op2 = Var y /\ x IN fn_pv P fn /\ y IN fn_pv P fn)) /\
  (i.inst_opcode = SUB ==> !y. op2 = Var y ==> y NOTIN fn_pv P fn)
Proof
  strip_tac >> fs[o2_ptr_ok_def,affine_pointer_ops_def,GSYM fn_pv_def] >>
  fs[fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]
QED

Triviality dalloca_bp_derived_step:
  o2_ptr_ok P fn /\ inst_wf i /\ MEM i (fn_insts fn) /\
  is_pointer_preserving_op i.inst_opcode /\
  MEM (Var v) i.inst_operands /\ v IN fn_pv P fn /\ MEM w i.inst_outputs /\
  bp_derives (bp_analyze cfg fn) (\i. MEM i (fn_insts fn)) v a ==>
  bp_derives (bp_analyze cfg fn) (\i. MEM i (fn_insts fn)) w a
Proof
  strip_tac >>
  `i.inst_opcode = ADD \/ i.inst_opcode = SUB \/
   i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI` by
    (Cases_on `i.inst_opcode` >> fs[is_pointer_preserving_op_def]) >>
  gvs[inst_wf_def] >>
  `inst_output i = SOME w` by
    (Cases_on `i.inst_outputs` >> gvs[LENGTH_EQ_NUM_compute,inst_output_def])
  >- (Cases_on `i.inst_operands` >> gvs[] >>
      Cases_on `t` >> gvs[] >>
      `?other. i.inst_operands = [Var v;other] \/
                i.inst_operands = [other;Var v]` by metis_tac[] >>
      pop_assum strip_assume_tac >>
      Cases_on `other` >> gvs[] >>
      FIRST [
        irule bp_derives_add_lit >> goal_assum (drule_at Any) >> simp[] >>
        goal_assum (drule_at Any) >> simp[] >> NO_TAC,
        irule bp_derives_add_label >> goal_assum (drule_at Any) >> simp[] >>
        goal_assum (drule_at Any) >> simp[] >> NO_TAC,
        irule bp_derives_add_var >> goal_assum (drule_at Any) >> simp[] >>
        goal_assum (drule_at Any) >> simp[] >>
        metis_tac[dalloca_affine_nonptr,dalloca_bp_nonptr_empty]])
  >- (`?other. i.inst_operands = [Var v;other]` by
        (Cases_on `i.inst_operands` >> gvs[] >>
         Cases_on `t` >> gvs[] >> metis_tac[dalloca_affine_nonptr]) >>
      pop_assum strip_assume_tac >>
      Cases_on `other` >> gvs[] >>
      FIRST [
        irule bp_derives_sub_lit >> goal_assum (drule_at Any) >> simp[] >>
        goal_assum (drule_at Any) >> simp[] >> NO_TAC,
        irule bp_derives_sub_label >> goal_assum (drule_at Any) >> simp[] >>
        goal_assum (drule_at Any) >> simp[] >> NO_TAC,
        irule bp_derives_sub_var >> goal_assum (drule_at Any) >> simp[] >>
        metis_tac[dalloca_affine_nonptr,dalloca_bp_nonptr_empty]])
  >- (Cases_on `i.inst_operands` >> gvs[] >>
      irule bp_derives_assign >> goal_assum (drule_at Any) >> simp[]) >>
  irule bp_derives_phi >> goal_assum (drule_at Any) >> simp[] >>
  metis_tac[phi_well_formed_var_pair,MEM_MAP,pairTheory.SND]
QED

Triviality dalloca_bp_derived:
  o2_ptr_ok P fn /\ fn_inst_wf fn /\
  MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\ inst_output da = SOME rd ==>
  !w. w IN pointer_derived_vars fn {rd} ==>
  bp_derives (bp_analyze cfg fn) (\i. MEM i (fn_insts fn)) w
             (Allocation da.inst_id)
Proof
  strip_tac >>
  `rd IN ptr_roots P fn` by
    (simp[ptr_roots_def] >> metis_tac[]) >>
  `pointer_derived_vars fn {rd} SUBSET
      {v | v IN fn_pv P fn /\
        bp_derives (bp_analyze cfg fn) (\i. MEM i (fn_insts fn)) v
                    (Allocation da.inst_id)}` suffices_by simp[SUBSET_DEF] >>
  irule ptr_derived_least >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (fs[fn_pv_def] >> metis_tac[pointer_derived_vars_closed,ptr_roots_finite]) >>
      irule dalloca_bp_derived_step >> gvs[fn_inst_wf_fn_insts,EVERY_MEM] >>
      metis_tac[]) >>
  simp[SUBSET_DEF] >> conj_tac
  >- (simp[fn_pv_def] >> metis_tac[pointer_derived_vars_roots,ptr_roots_finite,SUBSET_DEF]) >>
  irule bp_derives_dalloca >> goal_assum (drule_at Any) >> simp[]
QED

Theorem dalloca_derived_bp_singleton:
  dalloca_roots_isolated P fn /\ o2_ptr_ok P fn /\
  wf_function fn /\ fn_inst_wf fn /\ fn_inst_ids_distinct fn /\
  all_reachable fn /\
  MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\ inst_output da = SOME rd /\
  (!i. MEM i (fn_insts fn) /\
       (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA) /\
       inst_output i = SOME rd ==> i = da) /\
  w IN pointer_derived_vars fn {rd} ==>
  (?off. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) w =
         [Ptr (Allocation da.inst_id) off]) /\
  dfg_get_inst_by_id (dfg_build_function fn) da.inst_id = SOME da
Proof
  strip_tac >> conj_tac >-
   (qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
    `bp_derives bp (\i. MEM i (fn_insts fn)) w (Allocation da.inst_id)` by
      (simp[Abbr`bp`] >> metis_tac[dalloca_bp_derived]) >>
    `?off. MEM (Ptr (Allocation da.inst_id) off) (bp_get_ptrs bp w)` by
      (drule bp_derives_complete >> disch_then irule >>
       simp[Abbr`bp`] >> metis_tac[le_bp_analyze_handle_stable_general,bp_scan_production_complete]) >>
    `!a poff. MEM (Ptr (Allocation a) poff) (bp_get_ptrs bp w) ==> a = da.inst_id` by
      (rpt strip_tac >>
       qpat_x_assum `MEM (Ptr (Allocation a) _) _` mp_tac >>
       simp[Abbr`bp`] >> strip_tac >>
       drule_all dalloca_bp_listed_root >> strip_tac >>
       `r = rd` by (fs[dalloca_roots_isolated_def] >> metis_tac[]) >>
       `i = da` by metis_tac[] >> gvs[]) >>
    `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) bp` by
      simp[Abbr`bp`,bp_analyze_map_wf] >>
    `ALL_DISTINCT (MAP ptr_base (bp_get_ptrs bp w))` by fs[bp_map_wf_def] >>
    `!p. MEM p (bp_get_ptrs bp w) ==> ptr_base p = Allocation da.inst_id` by
      (rpt strip_tac >> Cases_on `p` >> rename1 `Ptr alloc _` >>
       Cases_on `alloc` >> gvs[ptr_base_def] >> metis_tac[]) >>
    Cases_on `bp_get_ptrs bp w` >> gvs[] >>
    rename1 `bp_get_ptrs bp w = h::t` >>
    Cases_on `t` >> gvs[MEM_MAP] >>
    Cases_on `h` >> gvs[ptr_base_def] >> metis_tac[]) >>
  metis_tac[function_ids_exact]
QED

Theorem dalloca_derived_bp_singleton_ssa:
  dalloca_roots_isolated P fn /\ o2_ptr_ok P fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
  all_reachable fn /\
  MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\ inst_output da = SOME rd /\
  w IN pointer_derived_vars fn {rd} ==>
  (?off. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) w =
         [Ptr (Allocation da.inst_id) off]) /\
  dfg_get_inst_by_id (dfg_build_function fn) da.inst_id = SOME da
Proof
  strip_tac >> irule dalloca_derived_bp_singleton >> simp[] >>
  conj_tac >-
   (rpt strip_tac >>
    mp_tac (Q.SPECL [`fn`,`i`,`da`,`rd`] ssa_outputs_same_inst) >>
    simp[GSYM fn_insts_def] >> fs[wf_ssa_def] >>
    metis_tac[inst_output_member]) >>
  metis_tac[]
QED
