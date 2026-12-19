Theory loadElimDynArith
Ancestors
  o2DynRootsDefs loadElimFrameVisits dfgDefs cfgDefs basePtrDefs
  pointerConfinedDefs pointerClosure lowerDloadPtrSupport unitLabelMapIdentity
  venomExecProofs venomInst finite_map pred_set list rich_list option

Definition le_dyn_arith_ok_def:
  le_dyn_arith_ok fn (vs : list_visit list) <=>
    let dfg = dfg_build_function fn in
    let bp = bp_analyze (cfg_analyze fn) fn in
    !k e inst s x y out aid off.
      k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
      inst.inst_operands = [Var x; Var y] /\ inst.inst_outputs = [out] /\
      bp_ptr_from_op bp (Var out) = SOME (Ptr (Allocation aid) off) /\
      ~bp_may_include_untracked_root dfg bp [] out /\
      allocation_is_dynamic dfg (Allocation aid) ==>
      (inst.inst_opcode = ADD ==>
         op_root (roots_at vs k).re_vars (Var x) = NONE \/
         op_root (roots_at vs k).re_vars (Var y) = NONE) /\
      (inst.inst_opcode = SUB ==>
         op_root (roots_at vs k).re_vars (Var y) = NONE)
End

Theorem le_op_root_some[local]:
  op_root roots op = SOME r <=>
  ?v. op = Var v /\ FLOOKUP roots v = SOME r
Proof
  Cases_on `op` >> simp[op_root_def]
QED

Theorem le_phi_root_source[local]:
  phi_root prev roots inst = SOME r ==>
  ?v. MEM (Var v) inst.inst_operands /\ FLOOKUP roots v = SOME r
Proof
  simp[phi_root_def, AllCaseEqs(), le_op_root_some] >>
  metis_tac[resolve_phi_MEM_el]
QED

Theorem le_derived_root_source[local]:
  gen_derived_root roots inst = SOME r ==>
  is_pointer_preserving_op inst.inst_opcode /\
  ?v. MEM (Var v) inst.inst_operands /\ FLOOKUP roots v = SOME r
Proof
  simp[gen_derived_root_def, AllCaseEqs(), le_op_root_some] >>
  rpt strip_tac >> gvs[is_pointer_preserving_op_def] >> metis_tac[]
QED

Theorem le_derived_output[local]:
  FINITE R /\ FDOM roots SUBSET pointer_derived_vars fn R /\
  MEM i (fn_insts fn) /\ is_pointer_preserving_op i.inst_opcode /\
  MEM (Var u) i.inst_operands /\ FLOOKUP roots u = SOME r /\
  MEM v i.inst_outputs ==>
  v IN pointer_derived_vars fn R
Proof
  strip_tac >>
  `u IN pointer_derived_vars fn R` by fs[FLOOKUP_DEF, SUBSET_DEF, AllCaseEqs()] >>
  metis_tac[pointer_derived_vars_closed]
QED

Theorem le_phis_roots_support[local]:
  !is.
    FINITE R /\ FDOM roots SUBSET pointer_derived_vars fn R /\
    EVERY (\i. MEM i (fn_insts fn)) is ==>
    FDOM (phis_roots prev roots is) SUBSET pointer_derived_vars fn R
Proof
  Induct >> simp[phis_roots_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> gvs[] >>
  irule set_prov_support >> simp[] >>
  rpt strip_tac >> drule le_phi_root_source >> strip_tac >>
  `is_pointer_preserving_op h.inst_opcode` by simp[is_pointer_preserving_op_def] >>
  `MEM v h.inst_outputs` by simp[] >>
  metis_tac[le_derived_output]
QED

Theorem le_visit_roots_support[local]:
  FINITE R /\ FDOM env.re_vars SUBSET pointer_derived_vars fn R ==>
  FDOM (visit_roots env (e,fn,i,s)).re_vars SUBSET pointer_derived_vars fn R
Proof
  strip_tac >>
  Cases_on `block_entry_visit fn s` >> Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  gvs[visit_roots_def, entry_roots_def] >>
  irule le_phis_roots_support >> simp[EVERY_MEM, fn_insts_MEM] >>
  metis_tac[lookup_block_MEM]
QED

Theorem le_gen_step_support[local]:
  FINITE R /\ FDOM env.re_vars SUBSET pointer_derived_vars fn R /\
  MEM i (fn_insts fn) /\
  (!out rest. (i.inst_opcode = DALLOCA \/ i.inst_opcode = BUMP) /\
              i.inst_outputs = out::rest ==> out IN R) ==>
  FDOM (gen_step i s env).re_vars SUBSET pointer_derived_vars fn R
Proof
  strip_tac >> Cases_on `dyn_alloc_site i s`
  >- (simp[gen_step_def] >>
      irule set_prov_support >> simp[] >>
      rpt strip_tac >> drule le_derived_root_source >> strip_tac >>
      `MEM v i.inst_outputs` by simp[] >>
      metis_tac[le_derived_output]) >>
  `i.inst_opcode = DALLOCA \/ i.inst_opcode = BUMP` by
    gvs[dyn_alloc_site_def, AllCaseEqs()] >>
  `R SUBSET pointer_derived_vars fn R` by simp[pointer_derived_vars_roots] >>
  Cases_on `i.inst_outputs` >>
  gvs[gen_step_def, FDOM_DRESTRICT, SUBSET_DEF, COND_RAND, COND_RATOR] >>
  metis_tac[]
QED

Theorem le_visit_fold_support[local]:
  !vs env.
    FINITE R /\ FDOM env.re_vars SUBSET pointer_derived_vars fn R /\
    EVERY (\(e,f,i,s). f = fn /\ MEM i (fn_insts fn)) vs /\
    (!i out rest. MEM i (fn_insts fn) /\
                  (i.inst_opcode = DALLOCA \/ i.inst_opcode = BUMP) /\
                  i.inst_outputs = out::rest ==> out IN R) ==>
    FDOM (FOLDL visit_step env vs).re_vars SUBSET pointer_derived_vars fn R
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[visit_step_def] >>
  rpt strip_tac >> first_x_assum irule >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule le_gen_step_support >> simp[le_visit_roots_support] >> metis_tac[]
QED

Theorem le_roots_at_pointer_derived:
  FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) ==>
  !fuel X k v r.
    k < LENGTH (frame_visits [] (trace_function fuel X fn s)) /\
    FLOOKUP (roots_at (frame_visits [] (trace_function fuel X fn s)) k).re_vars v =
      SOME r ==> v IN pointer_derived_vars fn R
Proof
  strip_tac >> rpt gen_tac >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X fn s)` >>
  strip_tac >>
  `EVERY (\(e,f,i,s). f = fn /\ MEM i (fn_insts fn)) vs` by
    (simp[EVERY_MEM] >> gen_tac >> rename1 `MEM visit vs ==> _` >>
     PairCases_on `visit` >> simp[Abbr`vs`] >> strip_tac >>
     drule le_frame_visits_insts >> simp[]) >>
  `FDOM (FOLDL visit_step empty_roots (TAKE k vs)).re_vars SUBSET
    pointer_derived_vars fn R` by
    (irule le_visit_fold_support >> simp[empty_roots_def] >>
     metis_tac[EVERY_TAKE]) >>
  `MEM (EL k vs) vs` by simp[EL_MEM] >>
  `?e i u. EL k vs = (e,fn,i,u)` by
    (qabbrev_tac `visit = EL k vs` >> PairCases_on `visit` >>
     fs[EVERY_MEM] >> qpat_x_assum `!x. MEM x vs ==> _` drule >> simp[]) >>
  `FDOM (roots_at vs k).re_vars SUBSET pointer_derived_vars fn R` by
    (simp[roots_at_def] >> irule le_visit_roots_support >> simp[]) >>
  fs[SUBSET_DEF, FLOOKUP_DEF, AllCaseEqs()]
QED

Theorem le_dyn_arith_ok_from_affine:
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) ==>
  !fuel X. le_dyn_arith_ok fn (frame_visits [] (trace_function fuel X fn s))
Proof
  strip_tac >> rpt gen_tac >> simp[le_dyn_arith_ok_def] >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X fn s)` >>
  rpt strip_tac >>
  `MEM inst (fn_insts fn)` by
    metis_tac[le_frame_visits_insts, EL_MEM, Abbr`vs`] >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    metis_tac[fn_insts_MEM] >>
  `!v. op_root (roots_at vs k).re_vars (Var v) <> NONE ==>
       v IN pointer_derived_vars fn R` by
    (simp[op_root_def, IS_SOME_EXISTS, GSYM IS_SOME_EQ_NOT_NONE] >>
     metis_tac[le_roots_at_pointer_derived, Abbr`vs`]) >>
  qpat_x_assum `affine_pointer_ops fn R` mp_tac >>
  simp[affine_pointer_ops_def] >>
  disch_then (qspecl_then [`bb`, `inst`, `Var x`, `Var y`] mp_tac) >>
  simp[] >> metis_tac[]
QED
