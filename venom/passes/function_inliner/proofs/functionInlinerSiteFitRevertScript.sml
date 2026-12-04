Theory functionInlinerSiteFitRevert
Ancestors
  functionInlinerSiteGuard functionInlinerSiteInv frameFiniteJointDecoration
  frameJointRevert jointRequestCut unitTransformDefs contextCodegenRel
  venomExecSemantics venomInst venomState venomWf list arithmetic

(* Cut-safe forwarding can leave the live simulation at the copy itself. *)
Theorem inl_fit_safe_head_suffix:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  inst.inst_opcode = RETURNDATACOPY /\
  in_revert_forward fn s /\ rfp_cut_safe_at fn s ==>
  ?bb j.
    joint_revert_suffix fn bb s.vs_inst_idx j
      (JointConfig stk PG G tn fn inst s oms om hs h) /\
    revert_forward_pair
      (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions)
      0 (j - s.vs_inst_idx)
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >> strip_tac
  >- (qexistsl_tac [`bb`, `j`] >> simp[joint_revert_suffix_def] >>
      conj_tac >- fs[revert_forward_pair_def] >>
      fs[rfp_cut_safe_at_def] >> metis_tac[]) >>
  drule_all forwarding_active_lookup >> strip_tac >>
  fs[revert_forward_pair_def] >> gvs[]
QED

(* The continuation need not run to the abort: any active endpoint fits. *)
Theorem inl_fit_revert_tail_allocation_fits:
  !w q.
    joint_segment C q w (JointConfig stk PG G tn current inst s oms om hs h) /\
    ALL_DISTINCT (fn_labels fn) /\ joint_revert_suffix fn bb i j q /\
    active_inst current inst s ==>
    inliner_allocation_fits vs C inst s
Proof
  Induct
  >- (simp[joint_segment_def] >> strip_tac >>
      drule_all joint_revert_suffix_opcode >> simp[] >> strip_tac >>
      simp[inliner_allocation_fits_def, dalloca_no_wrap_def]) >>
  Cases_on `h'` >> simp[joint_segment_def] >> rpt strip_tac >>
  drule_all joint_revert_suffix_step >> metis_tac[]
QED
