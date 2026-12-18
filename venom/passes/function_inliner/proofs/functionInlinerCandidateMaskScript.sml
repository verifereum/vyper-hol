Theory functionInlinerCandidateMask
Ancestors
  o2FunctionInlinerContract functionInlinerSiteShape functionInlinerOrigin
  fcgReachableContext
  functionInlinerSiteRun functionInlinerSiteShape functionInlinerOrigin
  functionInlinerContract functionInlinerDefs fmpLowerProps fcgDefs
  venomInst list arithmetic option pair

Theorem inliner_reachable_callee_lookup_at:
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions ==>
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                call.inst_operands = Label callee.fn_name::args)
Proof
  metis_tac[inliner_reachable_fn_lookup_self_at, inliner_reachable_call_target_not_self_at]
QED

Theorem inliner_reachable_callee_lookup:
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions ==>
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                call.inst_operands = Label callee.fn_name::args)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_reachable_callee_lookup_at))
QED

Triviality inline_at_site_mask_cong:
  !fns.
    (!caller. MEM caller fns ==>
       (if MEM caller.fn_name reach then inline_one_site caller callee id ist else NONE) =
       (if MEM caller.fn_name mask then inline_one_site caller callee id ist else NONE)) ==>
    inline_at_site reach callee id fns ist = inline_at_site mask callee id fns ist
Proof
  Induct >> simp[inline_at_site_def] >> metis_tac[]
QED

(* Reachability of the callee itself may change while processing the snapshot.
   Neither mask can select that record, as it cannot invoke itself. *)
Theorem inliner_snapshot_site_mask_at:
  inliner_shape_ok_at shape C /\
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                call.inst_operands = Label callee.fn_name::args) /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
  inline_at_site reach callee id C.ctx_functions ist =
    inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist /\
  lookup_function callee.fn_name (FST (inline_at_site reach callee id C.ctx_functions ist)) =
    SOME callee
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by metis_tac[inliner_shape_context_functions_at] >>
  `inline_one_site callee callee id ist = NONE` by
    (Cases_on `inline_one_site callee callee id ist` >> simp[] >>
     PairCases_on `x` >> metis_tac[inline_one_site_selected_call]) >>
  conj_tac
  >- (irule inline_at_site_mask_cong >> rpt strip_tac >>
      Cases_on `caller.fn_name = callee.fn_name`
      >- (`lookup_function caller.fn_name C.ctx_functions = SOME caller` by
            metis_tac[venomInstPropsTheory.lookup_function_self] >> gvs[]) >>
      fs[fcg_is_reachable_def]) >>
  Cases_on `inline_at_site reach callee id C.ctx_functions ist` >> simp[] >>
  drule_all inl_site_context_lookup >> strip_tac >> gvs[] >>
  Cases_on `caller.fn_name = callee.fn_name` >> gvs[]
QED

Theorem inliner_snapshot_site_mask:
  inliner_shape_ok C /\
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                call.inst_operands = Label callee.fn_name::args) /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
  inline_at_site reach callee id C.ctx_functions ist =
    inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist /\
  lookup_function callee.fn_name (FST (inline_at_site reach callee id C.ctx_functions ist)) =
    SOME callee
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_snapshot_site_mask_at))
QED

Theorem inliner_unreachable_callee_site_noop_at:
  inliner_shape_ok_at shape C /\
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~fcg_is_reachable (fcg_analyze C) callee.fn_name ==>
  inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist =
    (C.ctx_functions,ist)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by metis_tac[inliner_shape_context_functions_at] >>
  Cases_on `inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist` >>
  drule_all inl_site_context_lookup >> strip_tac >- gvs[] >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER, fcg_is_reachable_def] >>
     metis_tac[lookup_function_MEM]) >>
  drule inline_one_site_selected_call >> strip_tac >>
  drule_all inliner_root_invoke_at >> strip_tac >>
  gvs[reachable_ctx_def, MEM_FILTER]
QED

Theorem inliner_unreachable_callee_site_noop:
  inliner_shape_ok C /\
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~fcg_is_reachable (fcg_analyze C) callee.fn_name ==>
  inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist =
    (C.ctx_functions,ist)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_unreachable_callee_site_noop_at))
QED
