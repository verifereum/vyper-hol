Theory functionInlinerSiteReachScalarInputs
Ancestors
  functionInlinerSiteScalarStep functionInlinerSiteReachOperands
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerSiteFitDynamic functionInlinerContract
  frameRawProjection contextRawReachable fcgDefs ctxLookupAgree
  allocaFrontierBound unitTransformDefs o1PassContract
  o1ContractSimplifyCfgSrcFrame simplifyCfgAvailability
  unitShapeDefs fnBlockBodyHelpers stackPlanTypes o1LowerDloadOccurrence
  o1LowerDloadJointScalar frameRelocationScalarSteps pointerConfinedDefs
  memLocDefs ptrDiscipline venomExecSemantics venomExecProofs venomState
  venomWf venomInst list option

Theorem scalar_source_operands[local]:
  inliner_shape_ok C /\ o1_run_state_ok vs /\ i.inst_opcode <> PHI /\
  frame_reachable vs C stk PG G tn fn i st ==>
  label_positions_ok i /\ opaque_use_ok fn /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v st)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `ctx_wf C` by
    (qpat_x_assum `inliner_shape_ok C` mp_tac >>
     simp[inliner_shape_ok_def, o1_ctx_shape_def, LET_THM, ctx_wf_def,
          ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
          reachable_ctx_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    metis_tac[frame_reachable_raw, functionInlinerSiteShapeTheory.raw_prefix_in_reachable_ctx] >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\ fn_shape_ok fn` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `MEM i (fn_insts fn)` by
    metis_tac[scfg_frame_reachable_active, active_inst_mem_fn_insts] >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i st` by
    (irule scfg_frame_reachable_entry_root >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  fs[fn_shape_ok_def, EVERY_MEM] >>
  metis_tac[inst_shape_ok_def, scfg_frame_operand_defined]
QED

Theorem scalar_label_defined[local]:
  inl_scalar_opcode i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  label_positions_ok i /\ s.vs_labels = t.vs_labels /\
  step_inst_base j t = OK tp /\ MEM (Label l) i.inst_operands ==>
  IS_SOME (eval_operand (Label l) s)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode = ADD` by
    (CCONTR_TAC >>
     `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; ADD; CODECOPY]` by
       (qpat_x_assum `inl_scalar_opcode _` mp_tac >>
        simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def] >>
        strip_tac >> gvs[]) >>
     drule_all label_positions_ok_other >>
     disch_then (qspec_then `Label l` mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     simp[is_label_operand_def]) >>
  `MEM (Label l) j.inst_operands` by
    (simp[MEM_MAP] >> qexists_tac `Label l` >> simp[inl_map_operand_def]) >>
  `scalar_binary_opcode j.inst_opcode` by simp[scalar_binary_opcode_def] >>
  drule scalar_binary_dispatch >> strip_tac >>
  `exec_pure2 f j t = OK tp` by metis_tac[] >>
  drule exec_pure2_output >> strip_tac >>
  fs[eval_operand_def] >> metis_tac[eval_operand_def, IS_SOME_EXISTS]
QED

Theorem scalar_clean_conditions[local]:
  inl_scalar_opcode i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
  ~(inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
    inl_scalar_masked i.inst_opcode) ==>
  ~is_pointer_preserving_op i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE; LT; GT; EQ] /\
  ~MEM i.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] /\
  mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
  (!v. ~retpc_use_ok i v) /\
  !(fn:ir_function) tn s a.
    taint_ok fn tn i s /\ MEM a i.inst_operands ==> op_taint tn a = {}
Proof
  simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def,
       inl_scalar_affine_def, inl_scalar_compare_def, inl_scalar_masked_def] >>
  strip_tac >>
  simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def,
       retpc_use_ok_def, taint_ok_def] >> metis_tac[]
QED

Theorem scalar_clean_shape[local]:
  inl_scalar_ident op \/ inl_scalar_read1 op \/
  ~(inl_scalar_affine op \/ inl_scalar_compare op \/ inl_scalar_masked op \/
    is_read0_opcode op \/ MEM op [ASSIGN; PARAM; RETPC_PARAM]) ==>
  op <> ASSIGN /\
  ~(inl_scalar_affine op \/ inl_scalar_compare op \/ inl_scalar_masked op)
Proof
  simp[inl_scalar_ident_def, inl_scalar_read1_def, inl_scalar_affine_def,
       inl_scalar_compare_def, inl_scalar_masked_def] >> strip_tac >> gvs[]
QED

(* Availability supplies the actual mapped words; the binary judgment
   separately determines what those words agree on. *)
Theorem scalar_decoder_binary[local]:
  inl_available f.if_var f.if_state t /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  EVERY (\a. IS_SOME (eval_operand a f.if_state)) i.inst_operands /\
  (!a b x z y q.
     i.inst_operands = [a;b] /\
     eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
     eval_operand (inl_map_operand f.if_var a) t = SOME y /\
     eval_operand (inl_map_operand f.if_var b) t = SOME q ==>
     inl_scalar_binary_inputs sites dyn f tn i.inst_opcode a b x z y q) ==>
  !a b a' b'. i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] ==>
    ?x z y q. eval_operand a f.if_state = SOME x /\
      eval_operand b f.if_state = SOME z /\ eval_operand a' t = SOME y /\
      eval_operand b' t = SOME q /\
      inl_scalar_binary_inputs sites dyn f tn i.inst_opcode a b x z y q
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY (\a. IS_SOME (eval_operand a t)) j.inst_operands` by
    (asm_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >>
     Cases >> simp[inl_map_operand_def, eval_operand_def] >>
     fs[inl_available_def, EVERY_MEM, eval_operand_def] >> metis_tac[eval_operand_def]) >>
  rpt gen_tac >> strip_tac >> gvs[IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem inl_reach_aligned_scalar_decoded:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_scalar_opcode s.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\ wf_function s.rc_fn /\
  (s.rc_inst.inst_opcode = PARAM ==> w.rw_coframes = []) /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  ((inl_scalar_affine s.rc_inst.inst_opcode \/
    inl_scalar_compare s.rc_inst.inst_opcode \/
    inl_scalar_masked s.rc_inst.inst_opcode) ==>
   !a b x z y q.
     s.rc_inst.inst_operands = [a;b] /\
     eval_operand a w.rw_frame.if_state = SOME x /\
     eval_operand b w.rw_frame.if_state = SOME z /\
     eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y /\
     eval_operand (inl_map_operand w.rw_frame.if_var b) t.rc_state = SOME q ==>
     inl_scalar_binary_inputs w.rw_sites w.rw_dyn w.rw_frame s.rc_taint
       s.rc_inst.inst_opcode a b x z y q) ==>
  inl_scalar_decoded w.rw_sites w.rw_dyn w.rw_frame w.rw_occ_params s.rc_params
    s.rc_taint s.rc_inst t.rc_inst t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                    inl_reach_guarded_def, inl_reach_active_def, EVERY_DEF]) >>
  `s.rc_inst.inst_opcode <> PHI /\ step_inst_base t.rc_inst t.rc_state = OK tp` by
    metis_tac[inl_scalar_base] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all scalar_source_operands >> strip_tac >>
  `inl_available w.rw_frame.if_var w.rw_frame.if_state t.rc_state` by fs[] >>
  `s.rc_state.vs_labels = t.rc_state.vs_labels` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     fs[inl_available_def]) >>
  `EVERY (\a. IS_SOME (eval_operand a w.rw_frame.if_state)) s.rc_inst.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[eval_operand_def] >>
     rpt strip_tac >> irule (REWRITE_RULE[eval_operand_def] scalar_label_defined) >>
     simp[] >> metis_tac[]) >>
  `MEM s.rc_inst (fn_insts s.rc_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    metis_tac[inliner_guarded_access_def] >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `(inl_scalar_ident s.rc_inst.inst_opcode \/ inl_scalar_read1 s.rc_inst.inst_opcode \/
     ~(inl_scalar_affine s.rc_inst.inst_opcode \/ inl_scalar_compare s.rc_inst.inst_opcode \/
       inl_scalar_masked s.rc_inst.inst_opcode \/ is_read0_opcode s.rc_inst.inst_opcode \/
       MEM s.rc_inst.inst_opcode [ASSIGN; PARAM; RETPC_PARAM])) ==>
    !a. MEM a s.rc_inst.inst_operands ==>
      op_prov w.rw_frame.if_occ a = NONE /\ op_prov s.rc_prov a = NONE /\
      op_taint s.rc_taint a = {} /\
      eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = eval_operand a s.rc_state` by
    (disch_tac >> drule scalar_clean_shape >> strip_tac >>
     drule_all scalar_clean_conditions >> strip_tac >>
     rpt gen_tac >> disch_tac >>
     `op_prov s.rc_prov a = NONE /\ op_prov w.rw_occ a = NONE` by
       (drule inl_scalar_operand_provenance >> disch_then (qspec_then `a` mp_tac) >>
        simp[] >> metis_tac[]) >>
     `op_taint s.rc_taint a = {}` by
       (qpat_assum `!fn tn st op. _ ==> op_taint tn op = {}` irule >> simp[] >>
        qexistsl_tac [`s.rc_fn`, `s.rc_state`] >> simp[]) >>
     `!v. a = Var v ==> ~retpc_var s.rc_fn v` by
       (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >> simp[] >>
        qexistsl_tac [`s.rc_inst`, `s.rc_state`] >> gvs[]) >>
     `~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP]` by fs[] >>
     `(case a of Var v => Var (w.rw_frame.if_var v) | _ => a) =
       inl_map_operand w.rw_frame.if_var a` by
       (Cases_on `a` >> simp[inl_map_operand_def]) >>
     drule_all inl_reach_aligned_operands >>
     disch_then (strip_assume_tac o BETA_RULE o REWRITE_RULE[LET_THM]) >>
     qpat_x_assum `~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==> _` drule >>
     disch_then (qspec_then `a` mp_tac o CONJUNCT2) >> simp[]) >>
  PURE_REWRITE_TAC[inl_scalar_decoded_def] >> rpt conj_tac
  >- simp[]
  >- (disch_tac >> simp[LIST_REL_MAP2] >> irule EVERY2_refl >>
      rpt strip_tac >> metis_tac[])
  >- (disch_tac >> simp[EVERY_MEM] >> rpt strip_tac >> metis_tac[])
  >- (disch_tac >>
      qpat_x_assum `_ ==> !a b x z y q. _ ==> inl_scalar_binary_inputs _ _ _ _ _ _ _ _ _ _ _`
        drule >> strip_tac >>
      rpt gen_tac >> strip_tac >>
      drule_all scalar_decoder_binary >> disch_then ACCEPT_TAC)
  >- (disch_tac >> simp[] >> rpt strip_tac >>
      qpat_x_assum `inl_available _ _ t.rc_state`
        (qspec_then `u` mp_tac o CONJUNCT2 o REWRITE_RULE[inl_available_def]) >>
      simp[IS_SOME_EXISTS])
  >- (disch_tac >>
      `w.rw_coframes = []` by (qpat_assum `s.rc_inst.inst_opcode = PARAM ==> _` drule >> simp[]) >>
      fs[]) >>
  disch_tac >> simp[EVERY_MEM, retpc_var_def] >> rpt strip_tac >>
  drule_all copy_phi_var_seed >> simp[]
QED
