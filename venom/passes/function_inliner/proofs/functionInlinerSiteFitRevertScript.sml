Theory functionInlinerSiteFitRevert
Ancestors
  functionInlinerSiteGuard functionInlinerSiteInv frameFiniteJointDecoration
  frameJointRevert jointRequestCut unitTransformDefs contextCodegenRel
  frameJointTransition opcodeClass o1ContractSimplifyCfgSrcFrame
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
    (case q of JointConfig sk pa gp tt ft it st os om ht hist =>
       inliner_headroom_at C st) /\
    active_inst current inst s ==>
    inliner_allocation_fits vs C inst s /\ inliner_headroom_at C s
Proof
  Induct
  >- (simp[joint_segment_def] >> strip_tac >>
      drule_all joint_revert_suffix_opcode >> simp[] >> strip_tac >>
      simp[inliner_allocation_fits_def, dalloca_no_wrap_def]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  qx_gen_tac `cur` >> namedCases_on `cur` ["sk pa gp tt ft it st os om ht hist"] >>
  simp[joint_segment_def] >> strip_tac >>
  drule_all_then assume_tac joint_revert_suffix_step >>
  `active_inst ft it st` by
    (qhdtm_assum `joint_transition` (mp_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
     simp[] >> metis_tac[]) >>
  drule_all joint_revert_suffix_opcode >> strip_tac >>
  `!fuel post. step_inst fuel C it st = OK post ==>
      inliner_headroom_at C (post with vs_inst_idx := SUC st.vs_inst_idx)` by
    (rpt strip_tac >>
     `inliner_headroom_at C post` by
       (irule inliner_headroom_step >> simp[] >>
        qexistsl_tac [`fuel`, `it`, `st`] >> fs[]) >>
     fs[inliner_headroom_at_def]) >>
  first_x_assum irule >>
  qmatch_asmsub_abbrev_tac `joint_segment C dst w _` >>
  simp[] >> qexists_tac `dst` >> simp[Abbr `dst`] >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
  gvs[is_terminator_def]
  >- (first_x_assum (drule_then ACCEPT_TAC))
  >- (first_x_assum (drule_then ACCEPT_TAC))
  >- (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  drule step_inst_intret_opcodes >> simp[]
QED
