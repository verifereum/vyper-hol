Theory o2LatePhiElim
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared phiOrigins phiCopyRegion phiDefs phiTransform
  pointerClosure pointerConfinedDefs ptrDiscipline venomInst o1PassContract
  list pred_set

Theorem phi_var_operands_member:
  !ops u. MEM u (phi_var_operands ops) ==> MEM (Var u) ops
Proof
  recInduct phi_var_operands_ind >> simp[phi_var_operands_def] >> metis_tac[]
QED

Theorem get_origins_pointer_mutual[local]:
  (!dfg V vars fn R v.
     dfg = dfg_build_function fn /\ FINITE R /\
     v IN get_origins_list dfg V vars /\ v IN pointer_derived_vars fn R ==>
     ?u. MEM u vars /\ u IN pointer_derived_vars fn R) /\
  (!dfg V inst fn R v w.
     dfg = dfg_build_function fn /\ FINITE R /\ MEM inst (fn_insts fn) /\
     inst.inst_outputs = [w] /\ v IN get_origins dfg V inst /\
     v IN pointer_derived_vars fn R ==> w IN pointer_derived_vars fn R)
Proof
  ho_match_mp_tac get_origins_ind >> rpt conj_tac
  >- simp[get_origins_set_eqs]
  >- (rpt strip_tac >> gvs[] >>
      qpat_x_assum `_ IN get_origins_list _ _ (_::_)` mp_tac >>
      once_rewrite_tac[get_origins_set_eqs] >>
      Cases_on `dfg_lookup (dfg_build_function fn) v` >> gvs[]
      >- metis_tac[] >>
      drule dfg_build_function_lookup_correct >> strip_tac >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `_ IN get_origins _ _ _` mp_tac >>
  once_rewrite_tac[get_origins_set_eqs] >>
  Cases_on `inst.inst_opcode = PHI`
  >- (simp[] >> IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[]
      >- (strip_tac >> gvs[]) >>
      strip_tac >>
      `?u. MEM u (phi_var_operands inst.inst_operands) /\ u IN pointer_derived_vars fn R` by metis_tac[] >>
      irule pointer_derived_vars_closed >> simp[] >> qexistsl_tac [`inst`,`u`] >>
      simp[is_pointer_preserving_op_def, phi_var_operands_member]) >>
  Cases_on `inst.inst_opcode = ASSIGN` >> simp[]
  >- (Cases_on `assign_var_operand inst` >> simp[]
      >- (strip_tac >> gvs[]) >>
      rename1 `assign_var_operand inst = SOME u` >>
      IF_CASES_TAC >> simp[] >>
      Cases_on `dfg_lookup (dfg_build_function fn) u` >> simp[] >> strip_tac >> gvs[] >>
      `u IN pointer_derived_vars fn R` by metis_tac[dfg_build_function_lookup_correct] >>
      irule pointer_derived_vars_closed >> simp[] >> qexistsl_tac [`inst`,`u`] >>
      fs[is_pointer_preserving_op_def, assign_var_operand_def, AllCaseEqs()]) >>
  strip_tac >> gvs[]
QED

Theorem get_origins_pointer_forward[local]:
  FINITE R /\ MEM inst (fn_insts fn) /\ inst.inst_outputs = [w] /\
  v IN get_origins (dfg_build_function fn) V inst /\
  v IN pointer_derived_vars fn R ==>
  w IN pointer_derived_vars fn R
Proof
  metis_tac[get_origins_pointer_mutual]
QED

(* The way back, in the output function: from an input of a converted PHI the
   pointer closure of PhiElimination's output reaches the PHI's origin.  The
   region is the source function's, and no variable of it is a root, since a
   root is the output of an ALLOCA, a DALLOCA or a PARAM and wf_ssa gives a
   variable one defining instruction.  Nearest landed pieces:
   ptr_derived_least, copy_region_inst_inputs and phi_output_inst_map. *)
Theorem copy_region_pointer_derived_exit:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  R SUBSET ptr_roots P (phiTransform$transform_function fn) /\
  MEM i (fn_insts fn) /\ i.inst_outputs = [w] /\
  phi_single_origin (dfg_build_function fn) i = SOME v /\
  w IN region /\ copy_region fn region {v} /\
  MEM (Var u) i.inst_operands /\
  u IN pointer_derived_vars (phiTransform$transform_function fn) R ==>
  v IN pointer_derived_vars (phiTransform$transform_function fn) R
Proof
  cheat
QED

(* A converted PHI's origin is pointer-derived in the output function once one
   of the PHI's inputs is. *)
Theorem phi_single_origin_pointer_derived:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  R SUBSET ptr_roots P (phiTransform$transform_function fn) /\
  MEM i (fn_insts fn) /\
  phi_single_origin (dfg_build_function fn) i = SOME v /\
  MEM (Var u) i.inst_operands /\
  u IN pointer_derived_vars (phiTransform$transform_function fn) R ==>
  v IN pointer_derived_vars (phiTransform$transform_function fn) R
Proof
  strip_tac >> drule_all phi_single_origin_copy_region >>
  disch_then (qx_choose_then `out` (qx_choose_then `region` strip_assume_tac)) >>
  metis_tac[copy_region_pointer_derived_exit]
QED

Theorem phi_elim_late_ptr_row_fn:
  affine_pointer_ops fn (o2_roots P fn) /\ non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops (phiTransform$transform_function fn)
    (o2_roots P (phiTransform$transform_function fn)) /\
  non_mem_addr_ok (phiTransform$transform_function fn)
    (o2_roots P (phiTransform$transform_function fn)) /\
  non_ptr_store_ok (phiTransform$transform_function fn)
    (o2_roots P (phiTransform$transform_function fn))
Proof
  strip_tac >> qabbrev_tac `fn' = phiTransform$transform_function fn` >>
  `fn'.fn_name = fn.fn_name` by simp[Abbr `fn'`, transform_function_def] >>
  `!i. MEM i (fn_insts fn') ==> MEM i (fn_insts fn) \/
    ?src root out. MEM src (fn_insts fn) /\ src.inst_outputs = [out] /\
      root IN get_origins (dfg_build_function fn) {} src /\
      i = src with <|inst_opcode := ASSIGN; inst_operands := [Var root]|>` by
    (rpt strip_tac >> fs[Abbr `fn'`] >> drule phi_transform_function_inst_mem >>
     strip_tac >> gvs[transform_inst_def] >>
     Cases_on `phi_single_origin (dfg_build_function fn) src` >> gvs[] >>
     drule phi_single_origin_boundary >> simp[compute_origins_def] >> strip_tac >> disj2_tac >> qexistsl_tac [`src`,`x`,`out`] >> simp[]) >>
  `o2_roots P fn' SUBSET o2_roots P fn` by
    (simp[o2_roots_def, ptr_roots_def, alloca_roots_def, bump_roots_def, SUBSET_DEF] >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `I`, `R` |-> `o2_roots P fn`, `R'` |-> `o2_roots P fn'`,
                  `fn` |-> `fn`, `fn'` |-> `fn'`] affine_non_mem_transport) >>
  simp[FINITE_o2_roots] >> impl_tac >-
    (rpt conj_tac
     >- metis_tac[SUBSET_DEF, pointer_derived_vars_roots, FINITE_o2_roots]
     >- (rpt strip_tac >> first_x_assum drule >> strip_tac
         >- (irule pointer_derived_vars_closed >> simp[FINITE_o2_roots] >> metis_tac[]) >>
         gvs[] >> metis_tac[get_origins_pointer_forward, FINITE_o2_roots]) >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[le_nonmemory_opcodes_def] >>
     qexists_tac `i'` >> simp[LIST_REL_refl]) >> simp[]
QED
