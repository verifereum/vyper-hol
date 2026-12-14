Theory affineFoldingPointer
Ancestors
  affineFoldingSsa affineFoldingCorrectness affineFoldingBaseWalk
  affineFoldingDefs affineFoldingProofs instMapPointer pointerClosure
  pointerConfinedDefs ptrDiscipline ssaAvailabilityOrder
  loadElimNormalizeAvailability dfgAnalysisProps venomFnInstsProofs
  venomWf venomInst venomState list pred_set finite_map
  concretizeAllocationFree o1LowerDloadClosure basePtrConvergenceOrbit venomWfProps

Triviality af_inst_pointer_shape:
  result = af_transform_inst dfg info inst ==>
  (result.inst_outputs = inst.inst_outputs) /\
  (is_pointer_preserving_op result.inst_opcode =
   is_pointer_preserving_op inst.inst_opcode) /\
  (is_pointer_preserving_op inst.inst_opcode \/ result = inst)
Proof
  strip_tac >> gvs[] >>
  mp_tac af_transform_inst_rewrite >> strip_tac >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[is_pointer_preserving_op_def]
QED

Triviality af_rewrite_var_operands:
  af_rewrite_inst dfg info inst = SOME result ==>
  ?src base.
    inst.inst_opcode <> PHI /\ MEM src inst.inst_operands /\
    (!u. MEM (Var u) inst.inst_operands <=> src = Var u) /\
    (!u. MEM (Var u) result.inst_operands <=>
         af_effective_base dfg {} src base = Var u)
Proof
  strip_tac >>
  `inst.inst_opcode <> PHI` by
    (drule af_rewrite_inst_cases >> strip_tac >> fs[]) >>
  drule_then strip_assume_tac af_rewrite_inst_base_walk >>
  rename1 `eff = af_effective_base _ _ src lattice` >>
  qexistsl_tac [`src`,`lattice`] >> gvs[] >> metis_tac[]
QED

Triviality af_operand_pointer_classification:
  wf_function func /\ wf_ssa func /\
  rewrite = af_transform_inst (dfg_build_function func) (af_compute_fn_var_info func) /\
  (!inst v. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
    is_pointer_preserving_op inst.inst_opcode ==>
    (v IN pv <=> ?u.
      MEM (Var u) (if mapped then (rewrite inst).inst_operands else inst.inst_operands) /\
      u IN pv)) ==>
  !bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions ==>
    ((?u. MEM (Var u) (rewrite inst).inst_operands /\ u IN pv) <=>
     (?u. MEM (Var u) inst.inst_operands /\ u IN pv))
Proof
  strip_tac >>
  qpat_x_assum `rewrite = _` SUBST_ALL_TAC >>
  qabbrev_tac `rewrite =
    af_transform_inst (dfg_build_function func) (af_compute_fn_var_info func)` >>
  ho_match_mp_tac ssa_instruction_availability_ind >> simp[wf_ssa_def] >>
  `ssa_form func` by fs[wf_ssa_def] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `rewrite inst = inst` >> fs[] >>
  `af_rewrite_inst (dfg_build_function func) (af_compute_fn_var_info func) inst =
   SOME (rewrite inst)` by
    (mp_tac (Q.INST [`dfg` |-> `dfg_build_function func`,
        `info` |-> `af_compute_fn_var_info func`] af_transform_inst_rewrite) >>
     simp[GSYM (Abbr `rewrite`)]) >>
  drule_then strip_assume_tac af_rewrite_var_operands >>
  rename1 `!u. MEM (Var u) (rewrite inst).inst_operands <=>
               af_effective_base _ _ src lattice = Var u` >>
  qabbrev_tac `guard = \op. !v. op = Var v ==> def_available_at func bb (SOME inst) v` >>
  qabbrev_tac `value = \op. ?v. op = Var v /\ v IN pv` >>
  `guard src` by
    (simp[Abbr `guard`] >> rpt strip_tac >>
     irule ssa_non_phi_operand_available >> gvs[]) >>
  `!v prod arg.
     dfg_get_def (dfg_build_function func) v = SOME prod /\ guard (Var v) /\
     is_pointer_preserving_op prod.inst_opcode /\ prod.inst_opcode <> PHI /\
     MEM arg prod.inst_operands /\
     (!u. MEM (Var u) prod.inst_operands <=> arg = Var u) ==>
     guard arg /\ value (Var v) = value arg` by
    (rpt gen_tac >> strip_tac >>
     drule_then strip_assume_tac dfg_build_function_correct >>
     drule_then strip_assume_tac fn_insts_mem_block >>
     `def_available_at func bb (SOME inst) v` by fs[Abbr `guard`] >>
     `guard arg` by
       (fs[Abbr `guard`] >> rpt strip_tac >>
        irule le_available_via_definition >> simp[] >>
        qexistsl_tac [`bb'`,`prod`,`v`] >>
        gvs[] >> metis_tac[ssa_non_phi_operand_available]) >>
     qpat_x_assum `!db di v. _ ==> _` drule_all >> strip_tac >>
     qpat_x_assum `!inst v. _ ==> _` (qspecl_then [`prod`,`v`] mp_tac) >>
     Cases_on `mapped` >> simp[Abbr `value`] >> metis_tac[]) >>
  mp_tac (af_effective_base_cong |> INST_TYPE [alpha |-> bool] |>
    Q.INST [`guard` |-> `guard`, `value` |-> `value`] |>
    Q.SPECL [`dfg_build_function func`,`{}`,`src`,`lattice`]) >>
  impl_tac
  >- (simp[] >> conj_tac >> rpt gen_tac >> strip_tac
      >- (rename1 `prod.inst_operands = [arg]` >>
          qpat_x_assum `!v prod arg. _ ==> guard arg /\ _`
            (qspecl_then [`v`,`prod`,`arg`] mp_tac) >>
          simp[is_pointer_preserving_op_def] >> metis_tac[])
      >> rename1 `af_extract_val_lit prod = SOME (arg,lit)` >>
      drule_then strip_assume_tac af_extract_val_lit_cases >>
      qpat_x_assum `!v prod arg. _ ==> guard arg /\ _`
        (qspecl_then [`v`,`prod`,`arg`] mp_tac) >>
      simp[is_pointer_preserving_op_def] >> metis_tac[]) >>
  strip_tac >> fs[Abbr `value`]
QED

Triviality af_fn_insts_map:
  fn_insts (af_transform_function func) =
  MAP (af_transform_inst (dfg_build_function func) (af_compute_fn_var_info func))
    (fn_insts func)
Proof
  simp[Once af_function_as_inst_map, fn_insts_map_instructions]
QED

Triviality af_pointer_equations:
  wf_function func /\ ssa_form func /\ FINITE roots /\
  rewrite = af_transform_inst (dfg_build_function func) (af_compute_fn_var_info func) /\
  (!inst v. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
    is_pointer_preserving_op inst.inst_opcode ==> v NOTIN roots) ==>
  !mapped.
  !side pv inst v.
    side = (if mapped then af_transform_function func else func) /\
    pv = pointer_derived_vars side roots /\ MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
    is_pointer_preserving_op inst.inst_opcode ==>
    (v IN pv <=> ?u.
      MEM (Var u) (if mapped then (rewrite inst).inst_operands else inst.inst_operands) /\
      u IN pv)
Proof
  strip_tac >> Cases >> simp[] >> rpt strip_tac
  >- (imp_res_tac af_preserves_ssa_form >>
      `(rewrite inst).inst_outputs = inst.inst_outputs /\
        is_pointer_preserving_op (rewrite inst).inst_opcode` by
        metis_tac[af_inst_pointer_shape] >>
      irule ssa_pointer_derived_at_definition >>
      PURE_ONCE_REWRITE_TAC[GSYM (ASSUME
        ``rewrite = af_transform_inst (dfg_build_function func)
                       (af_compute_fn_var_info func)``)] >>
      conj_tac >- simp[] >>
      `fn_insts (af_transform_function func) = MAP rewrite (fn_insts func)` by
        simp[af_fn_insts_map] >>
      simp[MEM_MAP] >> metis_tac[])
  >> irule ssa_pointer_derived_at_definition >> metis_tac[]
QED

Theorem af_pointer_derived_vars:
  wf_function func /\ wf_ssa func /\ FINITE roots /\
  (!inst v. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
    is_pointer_preserving_op inst.inst_opcode ==> v NOTIN roots) ==>
  pointer_derived_vars (af_transform_function func) roots =
  pointer_derived_vars func roots
Proof
  strip_tac >>
  qabbrev_tac `rewrite =
    af_transform_inst (dfg_build_function func) (af_compute_fn_var_info func)` >>
  `ssa_form func` by fs[wf_ssa_def] >>
  `!mapped inst v. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
       is_pointer_preserving_op inst.inst_opcode ==>
       (v IN pointer_derived_vars
               (if mapped then af_transform_function func else func) roots <=>
        ?u. MEM (Var u) (if mapped then (rewrite inst).inst_operands else inst.inst_operands) /\
            u IN pointer_derived_vars
               (if mapped then af_transform_function func else func) roots)` by
    (mp_tac (Q.INST [`rewrite` |-> `rewrite`] af_pointer_equations) >>
     simp[] >> metis_tac[]) >>
  `!mapped bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions ==>
        ((?u. MEM (Var u) (rewrite inst).inst_operands /\
              u IN pointer_derived_vars
                     (if mapped then af_transform_function func else func) roots) <=>
         (?u. MEM (Var u) inst.inst_operands /\
              u IN pointer_derived_vars
                     (if mapped then af_transform_function func else func) roots))` by
    (rpt gen_tac >> strip_tac >>
     irule af_operand_pointer_classification >>
     qexistsl_tac [`bb`,`func`,`mapped`] >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`rewrite` |-> `rewrite`, `func'` |-> `af_transform_function func`]
    inst_map_pointer_derived_vars) >>
  impl_tac >| [ALL_TAC, simp[]] >>
  `fn_insts (af_transform_function func) = MAP rewrite (fn_insts func)` by
    simp[af_fn_insts_map] >> simp[] >>
  conj_tac >> rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fn_insts_mem_block >>
  `(rewrite inst).inst_outputs = inst.inst_outputs /\
    is_pointer_preserving_op (rewrite inst).inst_opcode =
    is_pointer_preserving_op inst.inst_opcode` by
    metis_tac[af_inst_pointer_shape] >>
  gvs[] >>
  metis_tac[]
QED

Triviality af_nonpropagating_insts:
  ~is_pointer_preserving_op inst.inst_opcode ==>
  (MEM inst (fn_insts (af_transform_function func)) <=> MEM inst (fn_insts func))
Proof
  strip_tac >> simp[af_fn_insts_map, MEM_MAP] >>
  metis_tac[af_inst_pointer_shape]
QED

Theorem af_ptr_roots:
  ptr_roots P (af_transform_function func) = ptr_roots P func
Proof
  rw[EXTENSION, ptr_roots_def, alloca_roots_def] >>
  `(af_transform_function func).fn_name = func.fn_name` by simp[af_transform_function_def] >>
  simp[] >>
  `!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
       ~is_pointer_preserving_op i.inst_opcode` by
    (rpt gen_tac >> strip_tac >> fs[is_pointer_preserving_op_def]) >>
  metis_tac[af_nonpropagating_insts]
QED

Triviality ptr_roots_nonpropagating:
  v IN ptr_roots P func ==>
  ?inst. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
    ~is_pointer_preserving_op inst.inst_opcode
Proof
  simp[ptr_roots_def, alloca_roots_def] >>
  strip_tac >> qexists_tac `inst` >> gvs[is_pointer_preserving_op_def] >>
  metis_tac[inst_output_member]
QED

Theorem af_fn_pv:
  wf_function func /\ wf_ssa func ==>
  fn_pv P (af_transform_function func) = fn_pv P func
Proof
  strip_tac >> simp[fn_pv_def, af_ptr_roots] >>
  irule af_pointer_derived_vars >> simp[FINITE_ptr_roots] >>
  rpt strip_tac >> drule ptr_roots_nonpropagating >> strip_tac >>
  fs[wf_ssa_def] >>
  metis_tac[fn_insts_mem_block, ssa_form_output_unique]
QED

Triviality af_rewrite_pointer_operand_checks:
  af_rewrite_inst dfg info inst = SOME result ==>
  ptr_use_ok P pv result /\
  (result.inst_opcode <> PHI /\ result.inst_opcode <> SUB) /\
  (!v1 v2. result.inst_opcode = ADD ==>
    result.inst_operands <> [Var v1; Var v2])
Proof
  strip_tac >> drule af_rewrite_inst_cases >> strip_tac >>
  gvs[ptr_use_ok_def, is_pointer_preserving_op_def]
QED

Triviality af_map_inst_cases:
  MEM result (fn_insts (af_transform_function func)) ==>
  MEM result (fn_insts func) \/
  ?inst. MEM inst (fn_insts func) /\
    af_rewrite_inst (dfg_build_function func) (af_compute_fn_var_info func) inst =
      SOME result
Proof
  simp[af_fn_insts_map, MEM_MAP] >> strip_tac >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function func`,
                  `info` |-> `af_compute_fn_var_info func`, `inst` |-> `y`] af_transform_inst_rewrite) >>
  metis_tac[]
QED

Theorem af_preserves_ptr_use_ok:
  wf_function func /\ wf_ssa func /\
  EVERY (ptr_use_ok P (fn_pv P func)) (fn_insts func) ==>
  EVERY (ptr_use_ok P (fn_pv P (af_transform_function func)))
    (fn_insts (af_transform_function func))
Proof
  strip_tac >> simp[af_fn_pv, EVERY_MEM] >> rpt strip_tac >>
  drule af_map_inst_cases >> fs[EVERY_MEM] >>
  metis_tac[af_rewrite_pointer_operand_checks]
QED

Theorem af_preserves_affine_pointer_ops:
  wf_function func /\ wf_ssa func /\
  affine_pointer_ops func (ptr_roots P func) ==>
  affine_pointer_ops (af_transform_function func) (ptr_roots P (af_transform_function func))
Proof
  strip_tac >>
  fs[affine_pointer_ops_def, GSYM fn_pv_def, af_fn_pv] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM inst (fn_insts (af_transform_function func))` by
    metis_tac[MEM_fn_insts] >>
  drule af_map_inst_cases >> strip_tac
  >- metis_tac[fn_insts_mem_block] >>
  drule af_rewrite_pointer_operand_checks >> simp[] >> metis_tac[]
QED

Theorem af_preserves_phi_pv_all_var:
  wf_function func /\ wf_ssa func /\
  phi_pv_all_var func (ptr_roots P func) ==>
  phi_pv_all_var (af_transform_function func) (ptr_roots P (af_transform_function func))
Proof
  strip_tac >>
  fs[phi_pv_all_var_def, GSYM fn_pv_def, af_fn_pv] >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts (af_transform_function func))` by
    metis_tac[MEM_fn_insts] >>
  drule af_map_inst_cases >> strip_tac
  >- metis_tac[fn_insts_mem_block] >>
  drule af_rewrite_pointer_operand_checks >> simp[] >> metis_tac[]
QED
