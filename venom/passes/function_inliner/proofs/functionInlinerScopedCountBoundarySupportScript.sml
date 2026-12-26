Theory functionInlinerScopedCountBoundarySupport
Ancestors
  ptrStaticDiscipline
  functionInlinerSiteStep o1LowerDloadJointRelation o1LowerDloadJointScalar unitTransformDefs venomState venomWf
  memLocDefs
  functionInlinerDecodeHeadroom
  functionInlinerRestoreLive
  functionInlinerScopedCountDefs
  functionInlinerScopedCountReplaySupport
  functionInlinerSiteRel frameRelocationGuardedValues o1LowerDloadOccurrence
  functionInlinerScopedFitCuts
  functionInlinerScopedRoom
  functionInlinerSiteAccessWindow
  functionInlinerSiteFitAllocGeometry
  functionInlinerSiteFitBlock
  functionInlinerSiteFitOrdinarySupport
  functionInlinerSiteGuard
  functionInlinerSiteReachAllocate
  functionInlinerSiteReachBranch
  functionInlinerSiteReachBranchPhiInputs
  functionInlinerSiteReachCalls
  functionInlinerSiteReachEffects
  functionInlinerSiteReachFit
  functionInlinerSiteReachForward
  functionInlinerSiteReachMemoryBytes
  functionInlinerSiteReachMemorySharedInputs
  functionInlinerSiteReachMemoryStep
  functionInlinerSiteReachOperands
  functionInlinerSiteReachOrdinaryPost
  functionInlinerSiteReachRanges
  functionInlinerSiteReachRewrite
  functionInlinerSiteReachScalar
  functionInlinerSiteReachScalarInputs
  functionInlinerSiteReachSync
  functionInlinerSiteReplayAdvanceMemoryArgs
  functionInlinerSiteReplayExit
  functionInlinerSiteRun
  functionInlinerSiteScalarStep
  functionInlinerSiteShape
  functionInlinerSpliceHistory
  lowerDloadPtrRetpcClean lowerDloadPtrRawReachable
  frameRawProjection[qualified,ignore_grammar] execEquivParamBase
  finite_map o1FrameLockstep unitShapeDefs o1PassContract contextActiveInstProps
  loweringBudgetPathDeterminism loweringBudgetStoreRecorder
  loweringCallBudgetHistory ptrDiscipline venomInst contextCodegenRel
  list rich_list
  o2FunctionInlinerContract

(* Diagnostic only. Original exported statements from the scoped line. *)

Triviality retpc_step_prov_clean:
  retpc_shape_ok fn /\ MEM i (fn_insts fn) /\
  (!v. retpc_var fn v ==> FLOOKUP G v = NONE) /\ retpc_var fn v ==>
  FLOOKUP (step_prov PG G i s) v = NONE
Proof
  strip_tac >> Cases_on `MEM v i.inst_outputs` >> simp[step_prov_def,FLOOKUP_set_prov] >>
  `i.inst_opcode = RETPC_PARAM \/ i.inst_opcode = PHI \/
   (i.inst_opcode = ASSIGN /\ ?w. i.inst_operands = [Var w] /\ retpc_var fn w)` by
    (fs[retpc_shape_ok_def] >> metis_tac[]) >>
  gvs[out_prov_def,first_prov_def,op_prov_def]
QED

Triviality retpc_phis_prov_clean:
  !code fn prev G v.
    retpc_shape_ok fn /\ EVERY (\i. MEM i (fn_insts fn)) code /\
    (!w. retpc_var fn w ==> FLOOKUP G w = NONE) /\ retpc_var fn v ==>
    FLOOKUP (phis_prov prev G code) v = NONE
Proof
  Induct >> simp[phis_prov_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_prov_def] >>
  Cases_on `MEM v h.inst_outputs` >> simp[FLOOKUP_set_prov]
  >- (`!w. MEM (Var w) h.inst_operands ==> retpc_var fn w` by
        (qpat_assum `retpc_shape_ok fn`
           (mp_tac o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
         disch_then (qspecl_then [`h`,`v`] mp_tac) >> simp[]) >>
      Cases_on `prev` >> simp[phi_prov_def] >>
      rename1 `resolve_phi lbl h.inst_operands` >>
      Cases_on `resolve_phi lbl h.inst_operands` >> simp[] >>
      rename1 `resolve_phi lbl h.inst_operands = SOME op` >>
      drule resolve_phi_MEM >> Cases_on `op` >> simp[op_prov_def] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality retpc_entry_prov_clean:
  retpc_shape_ok fn /\ (!v. retpc_var fn v ==> FLOOKUP G v = NONE) /\
  retpc_var fn v ==>
  FLOOKUP (entry_prov fn s G) v = NONE
Proof
  strip_tac >> Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[entry_prov_def] >> irule retpc_phis_prov_clean >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_def,FIND_MEM] >>
  qexists_tac `fn` >> simp[EVERY_MEM,fn_insts_def,fn_insts_blocks_MEM] >>
  metis_tac[]
QED

Theorem dload_frame_retpc_prov_clean:
  !vs C stk PG G tn fn inst s.
    frame_reachable F vs C stk PG G tn fn inst s ==>
    EVERY wf_function C.ctx_functions /\
    (!f i t. raw_reachable vs C f i t ==> retpc_shape_ok f) ==>
    MEM fn C.ctx_functions /\
    (!v. retpc_var fn v ==> FLOOKUP G v = NONE) /\
    (!cf. MEM cf stk ==> MEM cf.cf_fn C.ctx_functions /\
      !v. retpc_var cf.cf_fn v ==> FLOOKUP cf.cf_prov v = NONE)
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (simp[] >> metis_tac[lookup_function_MEM])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `retpc_shape_ok fn` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
      `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
      simp[] >> metis_tac[retpc_step_prov_clean])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `retpc_shape_ok fn` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
      simp[] >> metis_tac[retpc_entry_prov_clean])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      simp[] >> rpt strip_tac >> gvs[] >> metis_tac[lookup_function_MEM]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >> simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[] >> rpt strip_tac >> simp[FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem inl_fit_affine_inputs:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [ADD;SUB] /\
  (!a b. i.inst_operands = [a;b] ==>
    op_prov f.if_prov b = NONE \/ i.inst_opcode = ADD /\ op_prov f.if_prov a = NONE) /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  step_inst_base i f.if_state = OK post ==>
  ?a b v x z y w. i.inst_operands = [a;b] /\ i.inst_outputs = [v] /\
    eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
    eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    eval_operand (inl_map_operand f.if_var b) t = SOME w /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w /\
    (op_prov f.if_occ b = NONE /\ op_prov f.if_prov b = NONE \/
     i.inst_opcode = ADD /\ op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[] >>
  drule_all_then strip_assume_tac inl_binary_step_operands >>
  qpat_x_assum `MEM _ [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  `!op value. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME value ==>
     ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
       inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ op)
         (op_prov f.if_prov op) {} value y` by
    (rpt gen_tac >> strip_tac >>
     `!v. op = Var v ==> ~retpc_var f.if_fn v` by
       (gen_tac >> disch_tac >> irule inl_fit_regular_operand_non_retpc >>
        simp[] >> qexistsl_tac [`i`,`f.if_state`] >> fs[MEM]) >>
     `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by (fs[MEM] >> (bossLib.gvs [])) >>
     drule_all frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion >> strip_tac >>
     drule_all_then ACCEPT_TAC inl_fit_eval_unmasked_mapped) >>
  `?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ a)
         (op_prov f.if_prov a) {} x y` by
    (qpat_assum `!op value. _ ==> ?y. _` (qspecl_then [`a`,`x`] mp_tac) >> simp[]) >>
  `?w. eval_operand (inl_map_operand f.if_var b) t = SOME w /\
       inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ b)
         (op_prov f.if_prov b) {} z w` by
    (qpat_assum `!op value. _ ==> ?y. _` (qspecl_then [`b`,`z`] mp_tac) >> simp[]) >>
  `!op. op_prov f.if_prov op = NONE ==> op_prov f.if_occ op = NONE` by
    (gen_tac >> disch_tac >> drule o1LowerDloadOccurrenceTheory.occurrence_op_erasure >>
     disch_then (qspec_then `op` mp_tac) >> simp[o1LowerDloadOccurrenceTheory.occurrence_param_ok_def]) >>
  qpat_assum `!a b. i.inst_operands = [a;b] ==> _`
    (qspecl_then [`a`,`b`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem inl_fit_masked_binary_inputs:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [SHL;SHR;SAR;MUL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  taint_ok f.if_fn tn i f.if_state /\
  (!op. MEM op i.inst_operands ==> op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  step_inst_base i f.if_state = OK post ==>
  ?a b v x z y w. i.inst_operands = [a;b] /\ i.inst_outputs = [v] /\
    eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
    eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    eval_operand (inl_map_operand f.if_var b) t = SOME w /\
    word_agree_except (op_taint tn a) x y /\ word_agree_except (op_taint tn b) z w /\
    (i.inst_opcode <> MUL ==> x = y) /\
    (i.inst_opcode = MUL ==>
      (op_taint tn a = {} \/ (op_taint tn b = {} /\ (z = 0w \/ z = 1w))) /\
      (op_taint tn b = {} \/ (op_taint tn a = {} /\ (x = 0w \/ x = 1w))))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[] >>
  drule_all_then strip_assume_tac inl_binary_step_operands >>
  qpat_x_assum `MEM _ [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by (fs[MEM] >> metis_tac[]) >>
  drule inl_fit_mapped_regular_no_prov >>
  disch_then (qspec_then `i` mp_tac) >> simp[] >> disch_then assume_tac >>
  `?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       word_agree_except (op_taint tn a) x y` by
    (qpat_assum `!op value. _ ==> ?y. _` (qspecl_then [`a`,`x`] mp_tac) >> simp[]) >>
  `?w. eval_operand (inl_map_operand f.if_var b) t = SOME w /\
       word_agree_except (op_taint tn b) z w` by
    (qpat_assum `!op value. _ ==> ?y. _` (qspecl_then [`b`,`z`] mp_tac) >> simp[]) >>
  drule_all inl_fit_masked_binary_side >> strip_tac >>
  `i.inst_opcode <> MUL ==> x = y` by
    metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
  (bossLib.simp [])
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_alloc_fields, inl_reach_alloc_static_mem.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `step_taint i s sp tn = tn with
    <|t_mem := tn.t_mem UNION new_site_bytes s sp; t_var := tn.t_var |+ (v,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  `step_taint j t tp tt = tt with
    <|t_mem := tt.t_mem UNION new_site_bytes t tp; t_var := tt.t_var |+ (w,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  conj_tac >- fs[inl_reach_shared_taint_def] >>
  qpat_assum `step_inst_base i s = OK sp` (mp_then Any drule_all inl_reach_alloc_fields) >>
  strip_tac >>
  qpat_assum `step_inst_base j t = OK tp` (mp_then Any drule_all inl_reach_alloc_fields) >>
  strip_tac >>
  SUBGOAL_THEN ``new_site_bytes t tp = {} \/ new_site_bytes t tp = {a | c <= a /\ a < c+z}``
    assume_tac
  >- (Cases_on `FLOOKUP t.vs_allocas j.inst_id` >- fs[] >>
      PairCases_on `x` >> fs[]) >>
  irule inl_reach_alloc_static_mem >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!d l e. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e`
        (drule_then ACCEPT_TAC))
  >- (qpat_assum `ld_joint_geometry _ _ lo owners` mp_tac >>
      simp_tac (srw_ss()) [ld_joint_geometry_def] >> strip_tac >>
      qpat_assum `!id b c z. FLOOKUP _ id = SOME (b,c,z) ==> _`
        (qspecl_then [`key`,`b`,`c`,`z`] mp_tac) >>
      simp[FLOOKUP_UPDATE] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`new_site_bytes s sp`,`new_site_bytes t tp`,`tn`,`tt`] >>
  asm_simp_tac (srw_ss()) [] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id`
  >- (DISJ2_TAC >> asm_simp_tac (srw_ss()) [] >>
      rpt gen_tac >> strip_tac >>
      `key <> jd` by metis_tac[optionTheory.NOT_SOME_NONE] >>
      qpat_assum `ld_joint_geometry _ _ lo owners`
        (strip_assume_tac o REWRITE_RULE [ld_joint_geometry_def]) >>
      qpat_assum `!id jd b c z d e w. _ ==> _`
        (qspecl_then [`key`,`jd`,`b`,`c`,`z`,`d`,`e`,`l`] mp_tac) >>
      simp[FLOOKUP_UPDATE]) >>
  DISJ1_TAC >> PairCases_on `x` >> metis_tac[]
QED
*)
Theorem inl_projected_alloca_taints:
  i.inst_opcode = ALLOCA /\ j.inst_opcode = ALLOCA /\
  i.inst_operands = [Lit sz] /\ j.inst_operands = [Lit sz] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [w] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) /\
  (!b0 z0. FLOOKUP s.vs_allocas i.inst_id = SOME (b0,z0) ==>
    FLOOKUP sites key = SOME (b,c,z) /\ FLOOKUP t.vs_allocas j.inst_id = SOME (c,z)) /\
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==> FLOOKUP sites key = NONE) /\
  ld_joint_geometry (sites |+ (key,(b,c,z))) (FEMPTY : (num # num) |-> (num # num)) lo owners /\
  (!d l e. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e) /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo (sites |+ (key,(b,c,z))) dyn
    (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `step_taint i s sp tn = tn with
    <|t_mem := tn.t_mem UNION new_site_bytes s sp; t_var := tn.t_var |+ (v,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  `step_taint j t tp tt = tt with
    <|t_mem := tt.t_mem UNION new_site_bytes t tp; t_var := tt.t_var |+ (w,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  conj_tac >- fs[inl_reach_shared_taint_def] >>
  qpat_assum `step_inst_base i s = OK sp` (mp_then Any drule_all inl_reach_alloc_fields) >>
  strip_tac >>
  qpat_assum `step_inst_base j t = OK tp` (mp_then Any drule_all inl_reach_alloc_fields) >>
  strip_tac >>
  SUBGOAL_THEN ``new_site_bytes t tp = {} \/ new_site_bytes t tp = {a | c <= a /\ a < c+z}``
    assume_tac
  >- (Cases_on `FLOOKUP t.vs_allocas j.inst_id` >- fs[] >>
      PairCases_on `x` >> fs[]) >>
  irule inl_reach_alloc_static_mem >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!d l e. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e`
        (drule_then ACCEPT_TAC))
  >- (qpat_assum `ld_joint_geometry _ _ lo owners` mp_tac >>
      simp_tac (srw_ss()) [ld_joint_geometry_def] >> strip_tac >>
      qpat_assum `!id b c z. FLOOKUP _ id = SOME (b,c,z) ==> _`
        (qspecl_then [`key`,`b`,`c`,`z`] mp_tac) >>
      simp[FLOOKUP_UPDATE] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`new_site_bytes s sp`,`new_site_bytes t tp`,`tn`,`tt`] >>
  asm_simp_tac (srw_ss()) [] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id`
  >- (DISJ2_TAC >> asm_simp_tac (srw_ss()) [] >>
      rpt gen_tac >> strip_tac >>
      `key <> jd` by metis_tac[optionTheory.NOT_SOME_NONE] >>
      qpat_assum `ld_joint_geometry _ _ lo owners`
        (strip_assume_tac o REWRITE_RULE [ld_joint_geometry_def]) >>
      qpat_assum `!id jd b c z d e w. _ ==> _`
        (qspecl_then [`key`,`jd`,`b`,`c`,`z`,`d`,`e`,`l`] mp_tac) >>
      simp[FLOOKUP_UPDATE]) >>
  DISJ1_TAC >> PairCases_on `x` >> metis_tac[]
QED

Theorem inl_reach_live_ghost_step:
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  (i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]) /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs /\
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i s ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  pure_rewrite_tac [inl_reach_live_ghost_def] >>
  qx_gen_tac `v` >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `v IN FDOM post.vs_vars` by gvs[inl_frame_projection_def] >>
  `FLOOKUP g.if_occ v = FLOOKUP (occurrence_step f.if_owner HP H i sp) v /\
   FLOOKUP g.if_prov v = FLOOKUP (step_prov PG G i sp) v /\
   FLOOKUP g.if_tvar v = FLOOKUP (step_taint i s sp tn).t_var v` by
    (qpat_assum `inl_frame_projection (discarded DIFF set i.inst_outputs) g _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
     asm_simp_tac bool_ss [finite_mapTheory.FLOOKUP_DRESTRICT,
       inl_decode_mask_tvar_unmasked, pred_setTheory.IN_COMPL]) >>
  asm_simp_tac (srw_ss()) [o1LowerDloadOccurrenceTheory.occurrence_step_def, step_prov_def, step_taint_def,
    op_taint_def] >>
  Cases_on `MEM v i.inst_outputs`
  >- (`i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v]` by
        (fs[functionInlinerSiteStepTheory.inl_effect_outputs_def] >> metis_tac[MEM]) >>
      Cases_on `occurrence_out f.if_owner HP H i sp` >>
      Cases_on `out_prov PG G i sp` >> Cases_on `out_prov tPG tG j tp` >>
      gvs[set_prov_def, set_var_taint_def, finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_DRESTRICT]) >>
  `~MEM (f.if_var v) j.inst_outputs` by
    (gvs[functionInlinerSiteStepTheory.inl_effect_outputs_def, pred_setTheory.INJ_DEF, MEM_MAP, MEM] >> metis_tac[]) >>
  `v IN FDOM s.vs_vars /\ v NOTIN discarded` by
    (qpat_assum `_ SUBSET _ UNION _`
       (qspec_then `v` mp_tac o REWRITE_RULE [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_UNION]) >>
     fs[]) >>
  qpat_assum `inl_reach_live_ghost discarded sites dyn f tG tt.t_var`
    (qspec_then `v` mp_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
  impl_tac >- fs[inl_frame_projection_def] >>
  simp[runtimeProvenanceSourcesTheory.set_prov_non_output, ptrTaintCleanTheory.set_var_taint_lookup] >>
  fs[inl_frame_projection_def, finite_mapTheory.FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked,
    op_taint_def]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_prov_submaps.
Proof
  simp[inl_reach_live_ghost_def] >> metis_tac[inl_reach_prov_submaps]
QED
*)
Theorem inl_reach_live_ghost_submaps:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost discarded sites' dyn' f tG ttv
Proof
  simp[inl_reach_live_ghost_def] >> metis_tac[inl_reach_prov_submaps]
QED

(* TEMPORARILY CHEATED - verbatim replay stops on declaration order.
   The two same-theory live-ghost lemmas are declared after this body.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256) /\
    w2n t.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256)` by
    fs[dalloca_no_wrap_def, eval_operands_def] >>
  `out_prov PG G i sp = SOME (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) /\
   out_prov tPG tG j tp = SOME (w2n t.vs_fmp,venomLayout$ceil32 (w2n sz))` by
    (conj_tac >> irule lowerDloadLifetimeTheory.ld_dalloca_provenance >> metis_tac[]) >>
  `inl_reach_prov sites dyn' (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp)` by
    (Cases_on `venomLayout$ceil32 (w2n sz) = 0` >>
     fs[occurrence_out_def, inl_reach_prov_def, FLOOKUP_UPDATE]) >>
  `inl_reach_live_ghost discarded sites dyn' f tG tt.t_var` by
    metis_tac[inl_reach_live_ghost_submaps, SUBMAP_REFL] >>
  `out_taint tt j t SUBSET out_taint tn i s` by simp[out_taint_def] >>
  qpat_x_assum `dyn' = _` (K ALL_TAC) >>
  irule inl_reach_live_ghost_step >> simp[] >>
  qexistsl_tac [`G`,`H`,`HP`,`PG`,`f`,`fs`,`post`,`s`,`sp`,`tn`] >> gvs[]
QED
*)
Theorem inl_projected_dalloca_live_ghosts:
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ j.inst_operands = [rop] /\ i.inst_outputs = [v] /\
  eval_operand op s = SOME sz /\ eval_operand rop t = SOME sz /\
  dalloca_no_wrap i s /\ dalloca_no_wrap j t /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  dyn SUBMAP dyn' /\
  dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
    dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n t.vs_fmp)) /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn' g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256) /\
    w2n t.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256)` by
    fs[dalloca_no_wrap_def, eval_operands_def] >>
  `out_prov PG G i sp = SOME (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) /\
   out_prov tPG tG j tp = SOME (w2n t.vs_fmp,venomLayout$ceil32 (w2n sz))` by
    (conj_tac >> irule lowerDloadLifetimeTheory.ld_dalloca_provenance >> metis_tac[]) >>
  `inl_reach_prov sites dyn' (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp)` by
    (Cases_on `venomLayout$ceil32 (w2n sz) = 0` >>
     fs[occurrence_out_def, inl_reach_prov_def, FLOOKUP_UPDATE]) >>
  `inl_reach_live_ghost discarded sites dyn' f tG tt.t_var` by
    metis_tac[inl_reach_live_ghost_submaps, SUBMAP_REFL] >>
  `out_taint tt j t SUBSET out_taint tn i s` by simp[out_taint_def] >>
  qpat_x_assum `dyn' = _` (K ALL_TAC) >>
  irule inl_reach_live_ghost_step >> simp[] >>
  qexistsl_tac [`G`,`H`,`HP`,`PG`,`f`,`fs`,`post`,`s`,`sp`,`tn`] >> gvs[]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_alloc_dynamic_mem, inl_reach_dalloc_fields.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `step_inst_base i s = OK sp` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  strip_tac >>
  qpat_assum `step_inst_base j t = OK tp` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  strip_tac >>
  `step_taint i s sp tn = tn with
    <|t_mem := tn.t_mem UNION new_site_bytes s sp; t_var := tn.t_var |+ (v,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  `step_taint j t tp tt = tt with
    <|t_mem := tt.t_mem UNION new_site_bytes t tp; t_var := tt.t_var |+ (w,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  conj_tac >- fs[inl_reach_shared_taint_def] >>
  irule inl_reach_alloc_dynamic_mem >>
  rpt conj_tac
  >- (fs[ld_dyn_floor_ok_def] >> metis_tac[LESS_EQ_TRANS])
  >- (qpat_assum `inl_dynamic_geometry fl dyn s t` mp_tac >>
      rpt (pop_assum kall_tac) >> simp[inl_dynamic_geometry_def] >> metis_tac[])
  >- (fs[ld_dyn_floor_ok_def] >> decide_tac) >>
  qexistsl_tac [`tn`,`tt`] >> asm_simp_tac (srw_ss()) []
QED
*)
Theorem inl_projected_dalloca_taints:
  i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ j.inst_operands = [rop] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [w] /\
  eval_operand op s = SOME sz /\ eval_operand rop t = SOME sz /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  w2n sp.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) /\
  w2n tp.vs_fmp = w2n t.vs_fmp + venomLayout$ceil32 (w2n sz) /\
  fl <= w2n t.vs_fmp /\ ld_dyn_floor_ok fl lo sites FEMPTY /\
  inl_dynamic_geometry fl dyn s t /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo sites
    (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
       dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n t.vs_fmp))
    (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `step_inst_base i s = OK sp` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  strip_tac >>
  qpat_assum `step_inst_base j t = OK tp` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  strip_tac >>
  `step_taint i s sp tn = tn with
    <|t_mem := tn.t_mem UNION new_site_bytes s sp; t_var := tn.t_var |+ (v,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  `step_taint j t tp tt = tt with
    <|t_mem := tt.t_mem UNION new_site_bytes t tp; t_var := tt.t_var |+ (w,{})|>` by
    (irule inl_alloc_step_taint >> simp[]) >>
  conj_tac >- fs[inl_reach_shared_taint_def] >>
  irule inl_reach_alloc_dynamic_mem >>
  rpt conj_tac
  >- (fs[ld_dyn_floor_ok_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS])
  >- (qpat_assum `inl_dynamic_geometry fl dyn s t` mp_tac >>
      rpt (pop_assum kall_tac) >> simp[inl_dynamic_geometry_def] >> metis_tac[])
  >- (fs[ld_dyn_floor_ok_def] >> decide_tac) >>
  qexistsl_tac [`tn`,`tt`] >> asm_simp_tac (srw_ss()) []
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_memory_output_count, inl_reach_memory_taint_out, inl_reach_noptr_prov.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_reach_memory_taint_out >>
  `out_prov PG G i sp = NONE /\ occurrence_out f.if_owner HP H i sp = NONE /\
    out_prov tPG tG j tp = NONE` by
    (drule inl_reach_noptr_prov >> simp[]) >>
  drule_then assume_tac inl_reach_memory_output_count >>
  `i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]` by
    (Cases_on `i.inst_outputs` >> fs[] >>
     rename1 `i.inst_outputs = _::outs` >> Cases_on `outs` >> fs[]) >>
  irule inl_reach_live_ghost_step >> simp[] >>
  qexistsl_tac [`G`,`H`,`HP`,`PG`,`f`,`fs`,`post`,`s`,`sp`,`tn`] >>
  fs[inl_reach_prov_def]
QED
*)
Theorem inl_projected_memory_live_ghosts:
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_reach_memory_inputs R tn i s j t /\
  inl_reach_shared_taint tn tt /\ demand_taint R tn.t_mem tt.t_mem /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_reach_memory_taint_out >>
  `out_prov PG G i sp = NONE /\ occurrence_out f.if_owner HP H i sp = NONE /\
    out_prov tPG tG j tp = NONE` by
    (drule inl_reach_noptr_prov >> simp[]) >>
  drule_then assume_tac inl_reach_memory_output_count >>
  `i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]` by
    (Cases_on `i.inst_outputs` >> fs[] >>
     rename1 `i.inst_outputs = _::outs` >> Cases_on `outs` >> fs[]) >>
  irule inl_reach_live_ghost_step >> simp[] >>
  qexistsl_tac [`G`,`H`,`HP`,`PG`,`f`,`fs`,`post`,`s`,`sp`,`tn`] >>
  fs[inl_reach_prov_def]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_empty_fresh, inl_reach_memory_taint_mem, inl_reach_memory_taint_shared.
Proof
  simp_tac (srw_ss()) [inl_reach_mem_taint_demand] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (irule inl_reach_memory_taint_shared >> metis_tac[]) >>
  drule_all_then strip_assume_tac inl_reach_empty_fresh >>
  irule inl_reach_memory_taint_mem >> simp[] >> metis_tac[]
QED
*)
Theorem inl_projected_memory_taint_step:
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s j t /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
    inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')) /\
  LIST_REL (\a b. op_taint tt b SUBSET op_taint tn a) i.inst_operands j.inst_operands /\
  taint_var_bounded tt.t_var /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo sites dyn (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  simp_tac (srw_ss()) [inl_reach_mem_taint_demand] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (irule inl_reach_memory_taint_shared >> metis_tac[]) >>
  drule_all_then strip_assume_tac inl_reach_empty_fresh >>
  irule inl_reach_memory_taint_mem >> simp[] >> metis_tac[]
QED

Theorem inl_reach_alloc_nodynamic:
  ~ctx_has_dalloca C /\ inl_dynamic_geometry (dyn_floor C vs) dyn s t ==>
  dyn = FEMPTY
Proof
  strip_tac >>
  simp[finite_mapTheory.TO_FLOOKUP, FUN_EQ_THM] >> PairCases >>
  rename1 `FLOOKUP dyn (b,z) = NONE` >> Cases_on `FLOOKUP dyn (b,z)` >> simp[] >>
  fs[dyn_floor_def, inl_dynamic_geometry_def] >>
  qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >>
  strip_tac >>
  qpat_x_assum `(if ctx_has_dalloca C then _ else _) <= b` mp_tac >> simp[] >>
  `w2n s.vs_fmp < dimword (:256)` by simp[wordsTheory.w2n_lt] >> decide_tac
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_effect_mem, inl_reach_effect_shared.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac >- (drule_all inl_reach_effect_shared >> simp[]) >>
  drule_all inl_reach_effect_mem >> simp[]
QED
*)
Theorem inl_reach_effect_taint_step:
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
  inl_reach_effect_inputs lo sites dyn i s j t (OK sp) /\
  j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_outcomes = t.vs_outcomes /\
  sp.vs_outcomes = tp.vs_outcomes /\ sp.vs_returndata = tp.vs_returndata /\
  LIST_REL (request_agree_except D) sp.vs_requests tp.vs_requests ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo sites dyn (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac >- (drule_all inl_reach_effect_shared >> simp[]) >>
  drule_all inl_reach_effect_mem >> simp[]
QED

Triviality scoped_phi_effect_pair:
  !xs ys v.
    LIST_REL (inl_reach_phi_selection f t)
      (TAKE (phi_prefix_length xs) xs) (TAKE (phi_prefix_length ys) ys) /\
    INJ f.if_var UNIV UNIV ==>
    ?u. phi_eff f.if_state.vs_prev_bb v xs = SOME (Var u) /\
        phi_eff t.vs_prev_bb (f.if_var v) ys = SOME (Var (f.if_var u)) /\
        ((u = v /\ v NOTIN origin_phi_writes xs) \/
         ?i p. MEM i xs /\ i.inst_opcode = PHI /\ MEM v i.inst_outputs /\
          resolve_phi p i.inst_operands = SOME (Var u))
Proof
  Induct >> Cases_on `ys` >> simp[venomExecSemanticsTheory.phi_prefix_length_def,
    o1FrameLockstepTheory.phi_eff_def, o1FrameLockstepTheory.phi_read_def,
    frameOriginHistoryPreservationTheory.origin_phi_writes_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[AllCaseEqs()] >>
  rename1 `LIST_REL _ (TAKE _ (i::xs)) (TAKE _ (j::ys))` >>
  Cases_on `i.inst_opcode = PHI` >> Cases_on `j.inst_opcode = PHI` >>
  gvs[inl_reach_phi_selection_def] >> rename1 `i.inst_outputs = [vo]` >>
  Cases_on `v = vo`
  >- (qexists `u` >> simp[] >> qexistsl [`i`,`prev`] >> simp[]) >>
  `f.if_var v <> f.if_var vo` by (fs[pred_setTheory.INJ_DEF] >> (metisTools.METIS_TAC [])) >>
  first_x_assum (drule_then (qspec_then `v` mp_tac)) >>
  simp[o1FrameLockstepTheory.phi_eff_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality scoped_phi_effect_outside:
  !xs ys w.
    LIST_REL (inl_reach_phi_selection f t)
      (TAKE (phi_prefix_length xs) xs) (TAKE (phi_prefix_length ys) ys) /\
    (!v. w <> f.if_var v) ==>
    phi_eff t.vs_prev_bb w ys = SOME (Var w)
Proof
  Induct >> Cases_on `ys` >> simp[venomExecSemanticsTheory.phi_prefix_length_def,
    o1FrameLockstepTheory.phi_eff_def, o1FrameLockstepTheory.phi_read_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gvs[AllCaseEqs()] >>
  rename1 `LIST_REL _ (TAKE _ (i::xs)) (TAKE _ (j::ys))` >>
  Cases_on `i.inst_opcode = PHI` >> Cases_on `j.inst_opcode = PHI` >>
  gvs[inl_reach_phi_selection_def] >>
  first_x_assum (drule_then (qspec_then `w` mp_tac)) >>
  simp[o1FrameLockstepTheory.phi_eff_def, AllCaseEqs()]
QED

Triviality scoped_phi_var_effects:
  eval_phis s xs = OK post /\ phi_eff s.vs_prev_bb v xs = SOME (Var u) ==>
  (!k. lookup_var v (post with vs_inst_idx := k) = lookup_var u s) /\
  (!G. FLOOKUP (phis_prov s.vs_prev_bb G xs) v = FLOOKUP G u)
Proof
  strip_tac >> conj_tac
  >- (`lookup_var v post = lookup_var u s` by
        (drule makeSsaCurrentPhiBatchRuntimeTheory.current_phi_batch_lookup >>
         simp[venomStateTheory.eval_operand_def]) >>
      fs[venomStateTheory.lookup_var_def]) >>
  simp[o1FrameLockstepTheory.FLOOKUP_phis_prov, ptrDisciplineTheory.op_prov_def]
QED

Triviality scoped_phi_live_preserved:
  eval_phis f.if_state xs = OK sp /\
  LIST_REL (inl_reach_phi_selection f t)
    (TAKE (phi_prefix_length xs) xs) (TAKE (phi_prefix_length ys) ys) /\
  (!v j. v IN discarded /\ MEM j xs /\ j.inst_opcode = PHI ==>
    ~MEM (Var v) j.inst_operands) /\
  INJ f.if_var UNIV UNIV /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var ==>
  inl_reach_live_ghost (discarded DIFF origin_phi_writes xs) sites dyn
    (inl_reach_phi_frame f xs (sp with vs_inst_idx := k))
    (phis_prov t.vs_prev_bb tG ys) (phis_taint t.vs_prev_bb tt ys)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[inl_reach_live_ghost_def, inl_reach_phi_frame_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all scoped_phi_effect_pair >>
  disch_then (qspec_then `v` (qx_choose_then `u` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `u NOTIN discarded` by
    (qpat_x_assum `_ \/ (?i p. _)` strip_assume_tac
     >- gvs[] >>
     metis_tac[venomWfPropsTheory.resolve_phi_pair,cfgNormBaseTheory.phi_pairs_mem_var]) >>
  `u IN FDOM f.if_state.vs_vars` by
    (qpat_assum `eval_phis f.if_state _ = OK _`
       (mp_tac o Q.INST [`x` |-> `v`] o MATCH_MP makeSsaCurrentPhiBatchRuntimeTheory.current_phi_batch_lookup) >>
     simp[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def] >>
     simp[finite_mapTheory.FLOOKUP_DEF]) >>
  drule_all scoped_phi_var_effects >> strip_tac >>
  qpat_x_assum `inl_reach_live_ghost _ _ _ f _ _` mp_tac >>
  simp[inl_reach_live_ghost_def] >> disch_then (qspec_then `u` mp_tac) >>
  simp[o1FrameLockstepTheory.FLOOKUP_phis_prov, o1FrameLockstepTheory.var_taint_phis_taint,
       ptrDisciplineTheory.op_prov_def, ptrDisciplineTheory.op_taint_def,
       GSYM o1FrameLockstepTheory.var_taint_def]
QED

Triviality scoped_phi_zero_preserved:
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  eval_phis f.if_state sb.bb_instructions = OK sp /\ eval_phis t ys = OK tp /\
  LIST_REL (inl_reach_phi_selection f t)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length ys) ys) /\
  INJ f.if_var UNIV UNIV /\ inl_reach_zero_offsets f tG t ==>
  inl_reach_zero_offsets
    (inl_reach_phi_frame f sb.bb_instructions (sp with vs_inst_idx := k))
    (phis_prov t.vs_prev_bb tG ys) (tp with vs_inst_idx := m)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[inl_reach_zero_offsets_def,inl_reach_phi_frame_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all scoped_phi_effect_pair >>
  disch_then (qspec_then `v` (qx_choose_then `u` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `~retpc_var f.if_fn u` by
    (qpat_x_assum `_ \/ (?i p. _)` strip_assume_tac >- gvs[] >>
     metis_tac[frameRelocationPhiTheory.guarded_phi_classification,
               venomFnInstsProofsTheory.MEM_fn_insts,venomExecProofsTheory.lookup_block_MEM]) >>
  `(!n. lookup_var v (sp with vs_inst_idx := n) = lookup_var u f.if_state) /\
   (!G. FLOOKUP (phis_prov f.if_state.vs_prev_bb G sb.bb_instructions) v = FLOOKUP G u)` by
    (irule scoped_phi_var_effects >> simp[]) >>
  `(!n. lookup_var (f.if_var v) (tp with vs_inst_idx := n) = lookup_var (f.if_var u) t) /\
   (!G. FLOOKUP (phis_prov t.vs_prev_bb G ys) (f.if_var v) = FLOOKUP G (f.if_var u))` by
    (irule scoped_phi_var_effects >> simp[]) >>
  qpat_x_assum `inl_reach_zero_offsets f _ _` (mp_tac o REWRITE_RULE [inl_reach_zero_offsets_def]) >>
  disch_then (qspecl_then [`u`,`b0`,`b1`,`x`] mp_tac) >> fs[]
QED

Triviality scoped_phi_coframes_preserved:
  eval_phis t ys = OK tp /\
  LIST_REL (inl_reach_phi_selection f t)
    (TAKE (phi_prefix_length xs) xs) (TAKE (phi_prefix_length ys) ys) /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  EVERY (\g. inl_reach_live_ghost (saved_discarded g) sites dyn g tG tt.t_var /\
    inl_reach_zero_offsets g tG t) fs ==>
  EVERY (\g. inl_reach_live_ghost (saved_discarded g) sites dyn g
    (phis_prov t.vs_prev_bb tG ys) (phis_taint t.vs_prev_bb tt ys) /\
    inl_reach_zero_offsets g (phis_prov t.vs_prev_bb tG ys) (tp with vs_inst_idx := k)) fs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[EVERY_MEM] >> qx_gen_tac `g` >> disch_tac >>
  `!u. u IN FDOM g.if_state.vs_vars ==> phi_eff t.vs_prev_bb (g.if_var u) ys = SOME (Var (g.if_var u))` by
    (rpt strip_tac >> metis_tac[scoped_phi_effect_outside]) >>
  qpat_x_assum `EVERY _ fs` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `g` mp_tac) >> simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (qpat_x_assum `inl_reach_live_ghost _ _ _ g _ _` mp_tac >>
      simp[inl_reach_live_ghost_def, o1FrameLockstepTheory.FLOOKUP_phis_prov,
           o1FrameLockstepTheory.var_taint_phis_taint, ptrDisciplineTheory.op_prov_def,
           ptrDisciplineTheory.op_taint_def, GSYM o1FrameLockstepTheory.var_taint_def]) >>
  simp[inl_reach_zero_offsets_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `v IN FDOM g.if_state.vs_vars` by
    fs[venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DEF] >>
  `phi_eff t.vs_prev_bb (g.if_var v) ys = SOME (Var (g.if_var v))` by simp[] >>
  drule_all scoped_phi_var_effects >> strip_tac >>
  qpat_x_assum `inl_reach_zero_offsets g _ _` (mp_tac o REWRITE_RULE [inl_reach_zero_offsets_def]) >>
  disch_then (qspecl_then [`v`,`b0`,`b1`,`x`] mp_tac) >> fs[]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: scoped_phi_coframes_preserved, scoped_phi_live_preserved, scoped_phi_zero_preserved.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[contextCodegenRelTheory.enters_block_def, ptrDisciplineTheory.entry_prov_def,
      ptrDisciplineTheory.entry_taint_vars_def, frameOriginHistoryPreservationTheory.origin_entry_writes_def] >>
  conj_tac >- (irule scoped_phi_live_preserved >> metis_tac[]) >>
  conj_tac >- (irule scoped_phi_zero_preserved >> metis_tac[]) >>
  irule scoped_phi_coframes_preserved >> simp[EVERY_MEM] >>
  conj_tac
  >- (qpat_x_assum `EVERY _ fs` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> metis_tac[]) >>
  qexistsl [`f`, `sb.bb_instructions`] >> simp[]
QED
*)
Theorem inl_reach_entered_live_ghost:
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  lookup_block t.vs_current_bb tf.fn_blocks = SOME tb /\
  enters_block f.if_fn f.if_state sn /\ enters_block tf t tn /\
  LIST_REL (inl_reach_phi_selection f t)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) /\
  (!v j. v IN discarded /\ MEM j sb.bb_instructions /\ j.inst_opcode = PHI ==>
    ~MEM (Var v) j.inst_operands) /\
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  inl_vars_agree sites dyn f t /\ inl_available f.if_var f.if_state t /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\ inl_reach_zero_offsets f tG t /\
  EVERY (\g. inl_available g.if_var g.if_state t /\
    inl_reach_live_ghost (saved_discarded g) sites dyn g tG tt.t_var /\
    inl_reach_zero_offsets g tG t) fs ==>
  inl_reach_live_ghost (discarded DIFF origin_entry_writes f.if_fn f.if_state) sites dyn
    (inl_reach_phi_frame f sb.bb_instructions sn) (entry_prov tf t tG)
    (entry_taint_vars tf t tt).t_var /\
  inl_reach_zero_offsets (inl_reach_phi_frame f sb.bb_instructions sn) (entry_prov tf t tG) tn /\
  EVERY (\g. inl_reach_live_ghost (saved_discarded g) sites dyn g (entry_prov tf t tG)
    (entry_taint_vars tf t tt).t_var /\ inl_reach_zero_offsets g (entry_prov tf t tG) tn) fs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[contextCodegenRelTheory.enters_block_def, ptrDisciplineTheory.entry_prov_def,
      ptrDisciplineTheory.entry_taint_vars_def, frameOriginHistoryPreservationTheory.origin_entry_writes_def] >>
  conj_tac >- (irule scoped_phi_live_preserved >> metis_tac[]) >>
  conj_tac >- (irule scoped_phi_zero_preserved >> metis_tac[]) >>
  irule scoped_phi_coframes_preserved >> simp[EVERY_MEM] >>
  conj_tac
  >- (qpat_x_assum `EVERY _ fs` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> metis_tac[]) >>
  qexistsl [`f`, `sb.bb_instructions`] >> simp[]
QED

Triviality scoped_jump_source:
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable F vs C stk PG G ta fn i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_defs_reach_uses fn /\ active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst 0 C i s = OK (jump_to l s) ==>
  ?pb sb. lookup_block s.vs_current_bb fn.fn_blocks = SOME pb /\
    lookup_block l fn.fn_blocks = SOME sb /\ s.vs_inst_idx = PRE (LENGTH pb.bb_instructions) /\
    MEM l (bb_succs pb) /\
    (!j u. MEM j sb.bb_instructions /\ j.inst_opcode = PHI /\
     resolve_phi s.vs_current_bb j.inst_operands = SOME (Var u) ==> IS_SOME (lookup_var u s))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~s.vs_halted` by metis_tac[reachableNonhaltedTheory.frame_reachable_nonhalted_stack] >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  `step_inst_base i s = OK (jump_to l s)` by fs[venomExecSemanticsTheory.step_inst_non_invoke] >>
  drule_all source_phi_path >>
  disch_then (qx_choose_then `path_block` (qx_choose_then `path` strip_assume_tac)) >>
  drule_all source_branch_successor >>
  disch_then (qx_choose_then `pb` (qx_choose_then `sb` strip_assume_tac)) >>
  `path_block = pb` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `s.vs_inst_idx < LENGTH pb.bb_instructions` by
    (fs[contextCodegenRelTheory.active_inst_def] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM,venomExecProofsTheory.lookup_block_label,
               venomExecProofsTheory.same_label_same_block]) >>
  qexistsl [`pb`,`sb`] >> simp[] >> rpt strip_tac >>
  drule_all source_branch_phi_ready >> simp[]
QED

(* TEMPORARILY CHEATED - verbatim replay blocked by the absent functionInlinerScopedJumpPhiLayout theory.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all scoped_jump_source >>
  disch_then (qx_choose_then `pb` (qx_choose_then `sb` strip_assume_tac)) >>
  `?post. eval_phis tp tb.bb_instructions = OK post` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     qpat_assum `tp = jump_to _ _` (fn th => PURE_REWRITE_TAC[th]) >>
     simp[enters_block_def,venomStateTheory.jump_to_def] >> metis_tac[]) >>
  `MEM sb f.if_fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `!j. MEM j sb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels f.if_fn)) j.inst_operands` by metis_tac[] >>
  `(fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
      phi_prefix_length sb.bb_instructions <= site.site_index) /\
   (?edit.
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
      MAP (inline_inst_fields o edit) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
    !j. MEM j sb.bb_instructions /\ j.inst_opcode = PHI /\ phi_well_formed j.inst_operands ==>
      (edit j).inst_outputs = MAP f.if_var j.inst_outputs /\
      resolve_phi a.ia_state.vs_current_bb (edit j).inst_operands =
        OPTION_MAP (inl_map_operand f.if_var) (resolve_phi f.if_state.vs_current_bb j.inst_operands))` by
    (Cases_on `fs`
     >- (Cases_on `f.if_fn = site.site_caller`
         >- (mp_tac (Q.INST [`f` |-> `f`]
               (SPEC_ALL functionInlinerScopedJumpPhiLayoutTheory.scoped_jump_caller_phi_edit)) >>
             fs[]) >>
         fs[inl_site_frame_position_def] >>
         `tb = sb` by metis_tac[optionTheory.SOME_11] >>
         qexists `I` >> simp[inl_map_operand_id]) >>
     fs[] >> drule_all functionInlinerScopedJumpPhiLayoutTheory.scoped_jump_cloned_phi_edit >> simp[]) >>
  qexists `sb` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule prefix_phi_selection >> conj_tac
  >- (rpt strip_tac >> irule fnFrameStepsPhiTheory.phi_eval_member_result >>
      qexistsl [`post`,`TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions`] >>
      simp[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
      metis_tac[simplifyCfgFragmentsTheory.scfg_eval_phis_take_prefix]) >>
  qexistsl [`edit`,`f.if_state.vs_current_bb`,`a.ia_state.vs_current_bb`] >>
  simp[venomStateTheory.jump_to_def] >> rpt strip_tac >>
  rename1 `MEM src_phi (TAKE _ sb.bb_instructions)` >>
  `MEM src_phi sb.bb_instructions /\ src_phi.inst_opcode = PHI` by
    (conj_tac >- metis_tac[MEM_TAKE] >>
     qspec_then `sb.bb_instructions` mp_tac analysisSimProofsBaseTheory.phi_prefix_all_phi >>
     simp[EVERY_MEM] >> disch_then drule >> simp[]) >>
  `phi_well_formed src_phi.inst_operands` by
    metis_tac[EVERY_MEM,venomExecProofsTheory.fn_inst_wf_every_bb,cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  fs[venomStateTheory.lookup_var_def] >> metis_tac[]
QED
*)
Theorem inl_reach_jump_phi_inputs:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  active_inst f.if_fn i f.if_state /\
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable F vs C stk PG G staint f.if_fn i f.if_state /\
  wf_function f.if_fn /\ fn_inst_wf f.if_fn /\ fn_defs_reach_uses f.if_fn /\
  (!bb j. MEM bb f.if_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !name. op = Label name ==> MEM name (fn_labels f.if_fn)) j.inst_operands) /\
  is_terminator i.inst_opcode /\ ~tp.vs_halted /\
  enters_block a.ia_fn tp target /\
  tp = jump_to ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_state /\
  lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_fn.fn_blocks = SOME tb /\
  step_inst 0 C i f.if_state = OK (jump_to l f.if_state) ==>
  ?sb. lookup_block l f.if_fn.fn_blocks = SOME sb /\
    (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
      phi_prefix_length sb.bb_instructions <= site.site_index) /\
    LIST_REL (inl_reach_phi_selection (f with if_state := jump_to l f.if_state) tp)
      (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
      (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all scoped_jump_source >>
  disch_then (qx_choose_then `pb` (qx_choose_then `sb` strip_assume_tac)) >>
  `?post. eval_phis tp tb.bb_instructions = OK post` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     qpat_assum `tp = jump_to _ _` (fn th => PURE_REWRITE_TAC[th]) >>
     simp[enters_block_def,venomStateTheory.jump_to_def] >> metis_tac[]) >>
  `MEM sb f.if_fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `!j. MEM j sb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels f.if_fn)) j.inst_operands` by metis_tac[] >>
  `(fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
      phi_prefix_length sb.bb_instructions <= site.site_index) /\
   (?edit.
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
      MAP (inline_inst_fields o edit) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
    !j. MEM j sb.bb_instructions /\ j.inst_opcode = PHI /\ phi_well_formed j.inst_operands ==>
      (edit j).inst_outputs = MAP f.if_var j.inst_outputs /\
      resolve_phi a.ia_state.vs_current_bb (edit j).inst_operands =
        OPTION_MAP (inl_map_operand f.if_var) (resolve_phi f.if_state.vs_current_bb j.inst_operands))` by
    (Cases_on `fs`
     >- (Cases_on `f.if_fn = site.site_caller`
         >- (mp_tac (Q.INST [`f` |-> `f`]
               (SPEC_ALL functionInlinerScopedJumpPhiLayoutTheory.scoped_jump_caller_phi_edit)) >>
             fs[]) >>
         fs[inl_site_frame_position_def] >>
         `tb = sb` by metis_tac[optionTheory.SOME_11] >>
         qexists `I` >> simp[inl_map_operand_id]) >>
     fs[] >> drule_all functionInlinerScopedJumpPhiLayoutTheory.scoped_jump_cloned_phi_edit >> simp[]) >>
  qexists `sb` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule prefix_phi_selection >> conj_tac
  >- (rpt strip_tac >> irule fnFrameStepsPhiTheory.phi_eval_member_result >>
      qexistsl [`post`,`TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions`] >>
      simp[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
      metis_tac[simplifyCfgFragmentsTheory.scfg_eval_phis_take_prefix]) >>
  qexistsl [`edit`,`f.if_state.vs_current_bb`,`a.ia_state.vs_current_bb`] >>
  simp[venomStateTheory.jump_to_def] >> rpt strip_tac >>
  rename1 `MEM src_phi (TAKE _ sb.bb_instructions)` >>
  `MEM src_phi sb.bb_instructions /\ src_phi.inst_opcode = PHI` by
    (conj_tac >- metis_tac[MEM_TAKE] >>
     qspec_then `sb.bb_instructions` mp_tac analysisSimProofsBaseTheory.phi_prefix_all_phi >>
     simp[EVERY_MEM] >> disch_then drule >> simp[]) >>
  `phi_well_formed src_phi.inst_operands` by
    metis_tac[EVERY_MEM,venomExecProofsTheory.fn_inst_wf_every_bb,cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  fs[venomStateTheory.lookup_var_def] >> metis_tac[]
QED

Theorem inl_reach_live_ghost_coframes:
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j ==>
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g
      (step_prov tPG tG j tp) (step_taint j t tp tt).t_var) fs
Proof
  simp[functionInlinerSiteStepTheory.inl_effect_outputs_def, inl_reach_live_ghost_def, EVERY_MEM,
       MEM_MAP, step_prov_def, step_taint_def, op_taint_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `~MEM (g.if_var v) (MAP f.if_var i.inst_outputs)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  simp[runtimeProvenanceSourcesTheory.set_prov_non_output, ptrTaintCleanTheory.set_var_taint_lookup]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_projected_restore_ghost.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ g.if_state = u` by fs[inl_frame_projection_def] >>
  `!v. v IN FDOM u.vs_vars /\ v NOTIN discarded UNION removed /\
       ~retpc_var g.if_fn v ==>
    inl_reach_prov sites saved (FLOOKUP g.if_occ v) (FLOOKUP g.if_prov v)
      (FLOOKUP tG (g.if_var v)) /\
    op_taint (entry_taint with t_var := ttv) (Var (g.if_var v)) SUBSET
    op_taint (entry_taint with t_var := g.if_tvar) (Var v)` by
    (mp_tac (SPEC_ALL inl_reach_projected_restore_ghost) >>
     impl_tac >- fs[inl_reach_live_ghost_def] >> disch_then ACCEPT_TAC) >>
  qpat_assum `inl_reach_live_ghost discarded sites dyn f tG ttv`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
  pure_rewrite_tac [inl_reach_live_ghost_def] >>
  qx_gen_tac `v` >> strip_tac >>
  `v IN FDOM s.vs_vars /\ v NOTIN discarded /\ v NOTIN removed` by gvs[] >>
  Cases_on `retpc_var g.if_fn v` >- (
    `FLOOKUP G v = NONE` by metis_tac[] >>
    `FLOOKUP f.if_prov v = NONE /\ FLOOKUP g.if_prov v = NONE /\
     FLOOKUP f.if_tvar v = FLOOKUP g.if_tvar v` by
       fs[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked] >>
    qpat_assum `!v. v IN FDOM f.if_state.vs_vars /\ _ ==> _`
      (qspec_then `v` mp_tac) >>
    impl_tac >- gvs[] >>
    disch_then (fn th =>
      let
        val prov = SIMP_RULE (srw_ss())
          [inl_reach_prov_def, ASSUME ``FLOOKUP f.if_prov v = NONE``]
          (CONJUNCT1 th)
      in assume_tac prov >> assume_tac (CONJUNCT2 th) end) >>
    qpat_x_assum `FLOOKUP f.if_tvar v = FLOOKUP g.if_tvar v`
      (fn th => simp[inl_reach_prov_def, op_taint_def, GSYM th]) >>
    fs[op_taint_def]) >>
  qpat_assum `!v. v IN FDOM u.vs_vars /\ _ ==> _`
    (qspec_then `v` mp_tac) >> gvs[]
QED
*)
Theorem inl_reach_live_ghost_restore:
  inl_frame_projection discarded f s G H tv /\
  inl_frame_projection (discarded UNION removed) g u G H tv /\
  g.if_fn = f.if_fn /\ g.if_var = f.if_var /\ u.vs_vars = s.vs_vars /\
  inl_scratch_live_values removed saved dyn f t (restored_fmp:bytes32) /\
  (!v. retpc_var f.if_fn v ==> FLOOKUP G v = NONE) /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost (discarded UNION removed) sites saved g tG ttv
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ g.if_state = u` by fs[inl_frame_projection_def] >>
  `!v. v IN FDOM u.vs_vars /\ v NOTIN discarded UNION removed /\
       ~retpc_var g.if_fn v ==>
    inl_reach_prov sites saved (FLOOKUP g.if_occ v) (FLOOKUP g.if_prov v)
      (FLOOKUP tG (g.if_var v)) /\
    op_taint (entry_taint with t_var := ttv) (Var (g.if_var v)) SUBSET
    op_taint (entry_taint with t_var := g.if_tvar) (Var v)` by
    (mp_tac (SPEC_ALL inl_reach_projected_restore_ghost) >>
     impl_tac >- fs[inl_reach_live_ghost_def] >> disch_then ACCEPT_TAC) >>
  qpat_assum `inl_reach_live_ghost discarded sites dyn f tG ttv`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
  pure_rewrite_tac [inl_reach_live_ghost_def] >>
  qx_gen_tac `v` >> strip_tac >>
  `v IN FDOM s.vs_vars /\ v NOTIN discarded /\ v NOTIN removed` by gvs[] >>
  Cases_on `retpc_var g.if_fn v` >- (
    `FLOOKUP G v = NONE` by metis_tac[] >>
    `FLOOKUP f.if_prov v = NONE /\ FLOOKUP g.if_prov v = NONE /\
     FLOOKUP f.if_tvar v = FLOOKUP g.if_tvar v` by
       fs[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked] >>
    qpat_assum `!v. v IN FDOM f.if_state.vs_vars /\ _ ==> _`
      (qspec_then `v` mp_tac) >>
    impl_tac >- gvs[] >>
    disch_then (fn th =>
      let
        val prov = SIMP_RULE (srw_ss())
          [inl_reach_prov_def, ASSUME ``FLOOKUP f.if_prov v = NONE``]
          (CONJUNCT1 th)
      in assume_tac prov >> assume_tac (CONJUNCT2 th) end) >>
    qpat_x_assum `FLOOKUP f.if_tvar v = FLOOKUP g.if_tvar v`
      (fn th => simp[inl_reach_prov_def, op_taint_def, GSYM th]) >>
    fs[op_taint_def]) >>
  qpat_assum `!v. v IN FDOM u.vs_vars /\ _ ==> _`
    (qspec_then `v` mp_tac) >> gvs[]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_restore_prov.
Proof
  simp[inl_reach_live_ghost_def] >> strip_tac >> qx_gen_tac `v` >> strip_tac >>
  qpat_assum `!v. v IN FDOM _ /\ _ ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `retpc_var f.if_fn v`
  >- (`FLOOKUP f.if_prov v = NONE` by metis_tac[] >> fs[inl_reach_prov_def]) >>
  `lookup_var v f.if_state = SOME (f.if_state.vs_vars ' v)` by
    simp[lookup_var_def, FLOOKUP_DEF] >>
  mp_tac (Q.INST [`removed` |-> `{}:string set`, `x` |-> `f.if_state.vs_vars ' v`,
    `dst` |-> `FLOOKUP tG (f.if_var v)`] (SPEC_ALL inl_reach_restore_prov)) >>
  simp[]
QED
*)
Theorem inl_reach_live_ghost_saved:
  inl_scratch_live_values {} saved dyn f t (restored_fmp:bytes32) /\
  (!v. retpc_var f.if_fn v ==> FLOOKUP f.if_prov v = NONE) /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost discarded sites saved f tG ttv
Proof
  simp[inl_reach_live_ghost_def] >> strip_tac >> qx_gen_tac `v` >> strip_tac >>
  qpat_assum `!v. v IN FDOM _ /\ _ ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `retpc_var f.if_fn v`
  >- (`FLOOKUP f.if_prov v = NONE` by metis_tac[] >> fs[inl_reach_prov_def]) >>
  `lookup_var v f.if_state = SOME (f.if_state.vs_vars ' v)` by
    simp[lookup_var_def, FLOOKUP_DEF] >>
  mp_tac (Q.INST [`removed` |-> `{}:string set`, `x` |-> `f.if_state.vs_vars ' v`,
    `dst` |-> `FLOOKUP tG (f.if_var v)`] (SPEC_ALL inl_reach_restore_prov)) >>
  simp[]
QED

Theorem inl_reach_memory_inputs_shared_addr_only:
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP M i.inst_operands /\ taint_ok fn tn i ss /\
  (!a y. MEM a i.inst_operands /\ eval_operand (M a) ts = SOME y /\
    (MEM i.inst_opcode [ILOAD;ISTORE] \/
     (!v. a = Var v ==> ~ptr_addr_only v i)) ==>
    op_prov G a = NONE /\ ?x. eval_operand a ss = SOME x /\
                              word_agree_except (op_taint tn a) x y) /\
  (!writing io x y len.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    eval_operand io.iao_ofst ss = SOME x /\
    eval_operand (M io.iao_ofst) ts = SOME y /\ op_taint tn io.iao_ofst = {} /\
    MEM (w2n x,len)
      ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss)
    ==> (len <> 0 /\ op_prov G io.iao_ofst = NONE ==> w2n x + len <= lo)) /\
  step_inst fuel C' j ts = OK tp ==>
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i ss j ts
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!a. MEM i.inst_opcode [ILOAD;ISTORE] \/
      (!v. a = Var v ==> ~ptr_addr_only v i)` by
    (qpat_x_assum `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]` mp_tac >>
     simp[MEM] >> strip_tac >>
     simp[ptrStaticDisciplineTheory.ptr_addr_only_def, mem_write_ops_def, mem_read_ops_def]) >>
  `!a y. MEM a i.inst_operands /\ eval_operand (M a) ts = SOME y ==>
      op_prov G a = NONE /\ ?x. eval_operand a ss = SOME x /\
                                word_agree_except (op_taint tn a) x y` by
    metis_tac[] >>
  mp_tac (SPEC_ALL inl_reach_memory_inputs_shared) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem inl_reach_param_ghost_saved:
  inl_reach_param_ghost sites dyn HP PG tPG /\
  saved SUBMAP dyn /\ LENGTH PG <= LENGTH src /\
  inl_param_values sites saved bound HP PG src dst ==>
  inl_reach_param_ghost sites saved HP PG tPG
Proof
  simp[inl_reach_param_ghost_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `LIST_REL _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
  `LENGTH PG = LENGTH tPG` by fs[LENGTH_ZIP, arithmeticTheory.MIN_DEF] >>
  asm_simp_tac (srw_ss()) [LIST_REL_EL_EQN, LENGTH_ZIP, EL_ZIP] >>
  qx_gen_tac `k` >> strip_tac >>
  `k < LENGTH HP /\ k < LENGTH PG /\ k < LENGTH src` by decide_tac >>
  `k < LENGTH (ZIP (HP,PG))` by simp[] >>
  `EL k (ZIP (HP,PG)) = (EL k HP,EL k PG)` by (irule EL_ZIP >> simp[]) >>
  `inl_reach_prov sites dyn (EL k HP) (EL k PG) (EL k tPG)` by
    (qpat_assum `k < LENGTH (ZIP (HP,PG))` (fn bound =>
      qpat_assum `!n. n < LENGTH (ZIP _) ==> _` (qspec_then `k` (mp_tac o
        (fn th => MP th bound)))) >>
     qpat_assum `EL k (ZIP (HP,PG)) = _`
       (fn th => PURE_REWRITE_TAC [th] >> simp[pairTheory.UNCURRY, pairTheory.pair_case_thm])) >>
  `inl_value_agree_bounded sites saved bound (EL k HP) (EL k PG) {}
     (EL k src) (EL k dst)` by
    (qpat_assum `inl_param_values _ _ _ _ _ _ _`
      (mp_tac o CONJUNCT2 o REWRITE_RULE [inl_param_values_def]) >>
     disch_then (qspec_then `k` mp_tac) >> simp[]) >>
  Cases_on `EL k PG` >- fs[inl_reach_prov_def] >>
  PairCases_on `x` >> Cases_on `EL k HP` >>
  fs[inl_reach_prov_def] >>
  fs[functionInlinerSiteRelTheory.inl_value_agree_bounded_def, functionInlinerSiteRelTheory.inl_value_agree_def] >>
  qpat_assum `saved SUBMAP dyn`
    (mp_tac o Q.SPEC `(x0,x1)` o REWRITE_RULE [finite_mapTheory.SUBMAP_FLOOKUP_EQN]) >>
  simp[]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_reach_prov_submaps.
Proof
  simp[inl_reach_param_ghost_def] >> strip_tac >> irule LIST_REL_mono >>
  goal_assum (drule_at Any) >> simp[pairTheory.FORALL_PROD] >>
  metis_tac[inl_reach_prov_submaps]
QED
*)
Theorem inl_reach_param_ghost_submaps:
  inl_reach_param_ghost sites dyn HP PG tPG /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_reach_param_ghost sites' dyn' HP PG tPG
Proof
  simp[inl_reach_param_ghost_def] >> strip_tac >> irule LIST_REL_mono >>
  goal_assum (drule_at Any) >> simp[pairTheory.FORALL_PROD] >>
  metis_tac[inl_reach_prov_submaps]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: functionInlinerSiteReachBranch.inl_site_reach_phis_taint_var.
Proof
  ACCEPT_TAC functionInlinerSiteReachBranchTheory.inl_site_reach_phis_taint_var
QED
*)
Theorem inl_reach_phis_taint_var:
  !instrs. phis_taint prev (tn with t_var := tv) instrs =
      phis_taint prev (entry_taint with t_var := tv) instrs
Proof
  ACCEPT_TAC functionInlinerSiteReachBranchTheory.inl_reach_phis_taint_var
QED

Theorem inl_room_record_value_ghosts:
  lower_budget_path F (D,lo,explicit,C) root h marks p /\
  active_inst p.bp_fn i p.bp_state /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i p.bp_state = OK post /\
  active_inst p.bp_fn next (post with vs_inst_idx := SUC p.bp_state.vs_inst_idx) ==>
  ?marks' q.
    lower_budget_path F (D,lo,explicit,C) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks' q /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
    q.bp_state = post with vs_inst_idx := SUC p.bp_state.vs_inst_idx /\
    q.bp_params = p.bp_params /\
    q.bp_prov = step_prov p.bp_params p.bp_prov i post /\
    q.bp_taint = step_taint i p.bp_state post p.bp_taint
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `q = p with <|
    bp_state := post with vs_inst_idx := SUC p.bp_state.vs_inst_idx;
    bp_prov := step_prov p.bp_params p.bp_prov i post;
    bp_taint := step_taint i p.bp_state post p.bp_taint |>` >>
  `q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
   q.bp_state = post with vs_inst_idx := SUC p.bp_state.vs_inst_idx` by
    simp[Abbr `q`] >>
  mp_tac (Q.INST [`j` |-> `next`, `t` |-> `post`, `ctx` |-> `C`,
                  `checked` |-> `F`] (SPEC_ALL lower_budget_path_next)) >>
  impl_tac >- simp[Abbr `q`] >>
  disch_tac >> goal_assum drule >> simp[Abbr `q`]
QED

Triviality scalar_affine_centered_words:
  inl_scalar_affine opc /\
  inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn opc a d u v uu vv /\
  eval_operand a f.if_state = SOME u /\ eval_operand d f.if_state = SOME v /\
  eval_operand (inl_map_operand f.if_var a) t = SOME uu /\
  eval_operand (inl_map_operand f.if_var d) t = SOME vv /\
  (!k. a = Var k \/ d = Var k ==> ~retpc_var f.if_fn k) /\
  (!op. (op = a \/ op = d) /\ op_prov f.if_prov op = NONE ==>
    op_prov tG (inl_map_operand f.if_var op) = NONE) /\
  inl_reach_zero_offsets f tG t /\
  first_prov f.if_occ [a;d] = NONE /\ first_prov f.if_prov [a;d] = SOME (b,0) /\
  first_prov tG [inl_map_operand f.if_var a;inl_map_operand f.if_var d] = SOME (c,0) ==>
  (if opc = ADD then u + v else u - v) - n2w b =
  (if opc = ADD then uu + vv else uu - vv) - n2w c
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_scalar_binary_inputs_def] >>
  `!h g p q. h = NONE /\ g = NONE /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp) h g {} p q ==> p = q` by
    simp[functionInlinerSiteRelTheory.inl_value_agree_bounded_def,
         functionInlinerSiteRelTheory.inl_value_agree_def,
         frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
  Cases_on `op_prov f.if_prov d = NONE /\ op_prov f.if_occ d = NONE`
  >- (`v = vv /\ op_prov tG (inl_map_operand f.if_var d) = NONE` by metis_tac[] >>
      Cases_on `op_prov f.if_prov a` >> Cases_on `op_prov f.if_occ a` >>
      Cases_on `op_prov tG (inl_map_operand f.if_var a)` >> gvs[first_prov_def] >>
      `u - n2w b = uu - n2w c` by
        metis_tac[functionInlinerScopedCountReplaySupportTheory.inl_reach_zero_operand] >>
      Cases_on `opc = ADD` >> simp[] >>
      qpat_assum `u - n2w b = uu - n2w c` mp_tac >>
      simp[wordsTheory.WORD_ADD_SUB_SYM, wordsTheory.WORD_SUB_SUB3] >>
      metis_tac[wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM, wordsTheory.word_sub_def]) >>
  `opc = ADD /\ op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE` by metis_tac[] >>
  `u = uu /\ op_prov tG (inl_map_operand f.if_var a) = NONE` by metis_tac[] >>
  Cases_on `op_prov f.if_prov d` >> Cases_on `op_prov f.if_occ d` >>
  Cases_on `op_prov tG (inl_map_operand f.if_var d)` >> gvs[first_prov_def] >>
  `v - n2w b = vv - n2w c` by
    metis_tac[functionInlinerScopedCountReplaySupportTheory.inl_reach_zero_operand] >>
  simp[wordsTheory.WORD_ADD_SUB_ASSOC]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: scalar_affine_centered_words.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `j.inst_outputs = [f.if_var out]` by fs[functionInlinerSiteStepTheory.inl_effect_outputs_def] >>
  Cases_on `i.inst_opcode = PARAM`
  >- (mp_tac (SPEC_ALL inl_reach_zero_param_output) >> simp[]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (`?arg. i.inst_operands = [arg]` by
        (qpat_x_assum `inst_wf _` mp_tac >> simp[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]) >>
      Cases_on `arg` >>
      gvs[o1LowerDloadOccurrenceTheory.occurrence_out_def, out_prov_def, first_prov_def,
          op_prov_def, inl_map_operand_def, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
          AllCaseEqs()] >>
      rename1 `i.inst_operands = [Var arg]` >>
      `~retpc_var f.if_fn arg` by metis_tac[o1LowerDloadOpaqueTheory.non_retpc_assign_input, MEM] >>
      gvs[venomStateTheory.lookup_var_def, venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
      rename1 `eval_operand (Var arg) f.if_state = SOME value` >>
      qpat_x_assum `inl_reach_zero_offsets _ _ _` (mp_tac o REWRITE_RULE[inl_reach_zero_offsets_def]) >>
      disch_then (qspecl_then [`arg`,`b`,`c`,`value`] mp_tac) >>
      fs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def]) >>
  `inl_scalar_affine i.inst_opcode` by
    (qpat_x_assum `inl_scalar_opcode _` mp_tac >>
     qpat_x_assum `out_prov PG _ _ _ = _` mp_tac >> Cases_on `i.inst_opcode` >>
     simp[inl_scalar_opcode_def,inl_scalar_affine_def,out_prov_def,
          unitShapeDefsTheory.is_read0_opcode_def,
          frameRelocationScalarStepsTheory.scalar_binary_opcode_def]) >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[inl_scalar_affine_def] >>
  drule_all_then strip_assume_tac inl_binary_step_operands >>
  rename1 `i.inst_operands = [a;d]` >>
  `!k. a = Var k \/ d = Var k ==> ~retpc_var f.if_fn k` by
    (gen_tac >> disch_tac >> irule inl_fit_regular_operand_non_retpc >>
     simp[] >> qexistsl_tac [`i`,`f.if_state`] >> fs[inl_scalar_affine_def, MEM] >> metis_tac[]) >>
  qpat_x_assum `inl_scalar_affine _ ==> inl_scalar_decoded _ _ _ _ _ _ _ _ _` drule >>
  disch_then (strip_assume_tac o REWRITE_RULE[inl_scalar_decoded_def]) >>
  `?u argval uu vv. eval_operand a f.if_state = SOME u /\ eval_operand d f.if_state = SOME argval /\
    eval_operand (inl_map_operand f.if_var a) target = SOME uu /\
    eval_operand (inl_map_operand f.if_var d) target = SOME vv /\
    inl_scalar_binary_inputs sites dyn (w2n target.vs_fmp) f tn i.inst_opcode a d u argval uu vv` by
    (qpat_assum `_ ==> !a b a' b'. _` mp_tac >> impl_tac >- simp[] >>
     disch_then (qspecl_then [`a`,`d`,`inl_map_operand f.if_var a`,
                             `inl_map_operand f.if_var d`] mp_tac) >> simp[] >> metis_tac[]) >>
  `((if i.inst_opcode = ADD then u+argval else u-argval) - n2w b =
    (if i.inst_opcode = ADD then uu+vv else uu-vv) - n2w c)` by
    ((irule scalar_affine_centered_words >> rpt (goal_assum (drule_at Any)) >>
     qpat_assum `inl_scalar_affine i.inst_opcode` (strip_assume_tac o REWRITE_RULE[inl_scalar_affine_def,MEM]) >>
     gvs[o1LowerDloadOccurrenceTheory.occurrence_out_def, out_prov_def] >> (bossLib.gvs []))) >>
  qpat_x_assum `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  qpat_x_assum `inl_scalar_affine i.inst_opcode` (strip_assume_tac o REWRITE_RULE[inl_scalar_affine_def,MEM]) >>
  gvs[venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomExecSemanticsTheory.exec_pure2_def,
      venomStateTheory.lookup_var_def, venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_UPDATE]
QED
*)
Theorem inl_scalar_zero_output:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ MEM i (fn_insts f.if_fn) /\
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_effect_outputs f fs i j /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  (inl_scalar_affine i.inst_opcode ==> inl_scalar_decoded sites dyn f HP PG tn i j target) /\
  (!op. inl_scalar_affine i.inst_opcode /\ MEM op i.inst_operands /\ op_prov f.if_prov op = NONE ==>
    op_prov tG (inl_map_operand f.if_var op) = NONE) /\
  inl_reach_zero_offsets f tG target /\
  (i.inst_opcode = PARAM ==>
    LENGTH HP = LENGTH PG /\
    inl_reach_zero_param_offsets HP PG tPG f.if_state.vs_params target.vs_params) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j target = OK tp ==>
  !out b c x. i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
    occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
    out_prov PG f.if_prov i sp = SOME (b,0) /\
    out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
    ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `j.inst_outputs = [f.if_var out]` by fs[inl_effect_outputs_def] >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (mp_tac (Q.INST [`t` |-> `target`] (SPEC_ALL scalar_zero_assign)) >> simp[]) >>
  Cases_on `i.inst_opcode = PARAM`
  >- (mp_tac (SPEC_ALL inl_reach_zero_param_output) >> simp[]) >>
  `inl_scalar_affine i.inst_opcode` by
    (`out_prov PG f.if_prov i sp <> NONE` by simp[] >> drule_all scalar_prov_cases >> simp[]) >>
  `?a d. i.inst_operands = [a;d]` by
    (qpat_assum `inl_scalar_affine i.inst_opcode`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_scalar_affine_def]) >>
     qpat_assum `i.inst_opcode = _` (fn th =>
       qpat_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def, th])) >>
     simp_tac (srw_ss()) [LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  pop_assum strip_assume_tac >>
  `!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def, inl_scalar_affine_def, MEM] >>
  `!op v. MEM op i.inst_operands /\ op = Var v ==> ~retpc_var f.if_fn v` by
    metis_tac[ld_active_operand_non_retpc] >>
  qpat_assum `inl_scalar_affine i.inst_opcode ==> inl_scalar_decoded _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  `!op. MEM op i.inst_operands /\ op_prov f.if_prov op = NONE ==>
    op_prov tG (inl_map_operand f.if_var op) = NONE` by simp[] >>
  qpat_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_scalar_decoded_def]) >>
  `?u v u' v'. eval_operand a f.if_state = SOME u /\
    eval_operand d f.if_state = SOME v /\
    eval_operand (inl_map_operand f.if_var a) target = SOME u' /\
    eval_operand (inl_map_operand f.if_var d) target = SOME v' /\
    inl_scalar_binary_inputs sites dyn (w2n target.vs_fmp) f tn i.inst_opcode a d u v u' v'` by
    (qpat_assum `_ ==> !a b a' b'. _` mp_tac >> impl_tac >- simp[] >>
     disch_then (qspecl_then [`a`,`d`,`inl_map_operand f.if_var a`,`inl_map_operand f.if_var d`]
       mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`t` |-> `target`] (SPEC_ALL scalar_zero_affine)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem lower_budget_entry_point_members:
  lower_budget_entry_point vs C p ==>
  p.bp_stack = [] /\ MEM p.bp_fn C.ctx_functions
Proof
  simp[lower_budget_entry_point_def] >> metis_tac[lookup_function_MEM]
QED

Theorem lower_budget_entry_point_reachable_while:
  lower_budget_entry_point vs C p /\ active_inst p.bp_fn i p.bp_state ==>
  frame_reachable_while F Q vs C p.bp_stack p.bp_params p.bp_prov p.bp_taint p.bp_fn i p.bp_state
Proof
  simp[lower_budget_entry_point_def] >>
  metis_tac[frame_reachable_while_entry]
QED

Theorem lower_budget_entry_point_unique:
  lower_budget_entry_point vs C p /\ lower_budget_entry_point vs C q ==> p = q
Proof
  simp [lower_budget_entry_point_def] >> rpt strip_tac >>
  rename1 `fn_entry_label p.bp_fn = SOME a` >>
  rename1 `fn_entry_label q.bp_fn = SOME b` >>
  `p.bp_fn = q.bp_fn` by metis_tac[optionTheory.SOME_11] >>
  `a = b` by metis_tac[optionTheory.SOME_11] >>
  `p.bp_state = q.bp_state` by (fs[enters_block_def] >> gvs[]) >>
  simp[lower_budget_point_component_equality]
QED

Theorem lower_budget_path_reachable_while:
  !checked cfg root history marks q.
    lower_budget_path checked cfg root history marks q ==>
    !D lo explicit C Q vs.
      cfg = (D,lo,explicit,C) /\
      (!i. active_inst root.bp_fn i root.bp_state ==>
        frame_reachable_while F Q vs C root.bp_stack root.bp_params
          root.bp_prov root.bp_taint root.bp_fn i root.bp_state) /\
      EVERY (lower_event_obeys Q) history ==>
      !i. active_inst q.bp_fn i q.bp_state ==>
        frame_reachable_while F Q vs C q.bp_stack q.bp_params
          q.bp_prov q.bp_taint q.bp_fn i q.bp_state
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[EVERY_APPEND, lower_event_obeys_def] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`Q`, `vs`] mp_tac) >> simp[] >>
  disch_then (drule_then assume_tac)
  >- metis_tac[SRULE [mode_step_taint_false]
      (Q.SPEC `F` frame_reachable_while_next)]
  >- metis_tac[frame_reachable_while_block]
  >- metis_tac[SRULE [callee_entry_taint_false]
      (Q.SPEC `F` frame_reachable_while_call)]
  >- metis_tac[frame_reachable_while_ret]
QED

Theorem lower_budget_frame_history_while[local]:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while F Q vs ctx stk PG G tn fn inst s ==>
    !D lo explicit. ~vs.vs_halted ==>
    ?name entry lbl entered h marks.
      ctx.ctx_entry = SOME name /\
      lookup_function name ctx.ctx_functions = SOME entry /\
      fn_entry_label entry = SOME lbl /\
      enters_block entry
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      lower_budget_path F (D,lo,explicit,ctx)
        <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
           bp_taint := entry_taint; bp_fn := entry; bp_state := entered |>
        h marks
        <| bp_stack := stk; bp_params := PG; bp_prov := G;
           bp_taint := tn; bp_fn := fn; bp_state := s |> /\
      EVERY (lower_event_obeys Q) h
Proof
  ho_match_mp_tac (SRULE [mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` frame_reachable_while_ind)) >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >- suspend "ret"
QED

Resume lower_budget_frame_history_while[entry]:
  (rename1 `ctx.ctx_entry = SOME entry_name` >>
      rename1 `fn_entry_label entry_fn = SOME entry_label` >>
      rename1 `enters_block entry_fn _ entry_state` >>
      qexistsl_tac [`entry_name`, `entry_fn`, `entry_label`,
                    `entry_state`, `[]`, `[]`] >>
      simp[] >> irule lower_budget_path_entry >>
      simp[] >> conj_tac
      >- (fs[contextCodegenRelTheory.enters_block_def] >>
          drule venomExecProofsTheory.eval_phis_preserves_halted >> simp[]) >>
      metis_tac[])
QED

Resume lower_budget_frame_history_while[next]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `step_inst fuel0 ctx0 i0 pre0 = OK post0` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `i0`, `j` |-> `inst'`, `fuel` |-> `fuel0`, `t` |-> `post0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := PG0;
                      bp_prov := step_prov PG0 G0 i0 post0;
                      bp_taint := step_taint i0 pre0 post0 tn0;
                      bp_fn := fn0;
                      bp_state := post0 with vs_inst_idx := SUC pre0.vs_inst_idx |>`]
          (SPEC_ALL lower_budget_path_next))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[block]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `step_inst fuel0 ctx0 i0 pre0 = OK post0` >>
      rename1 `enters_block fn0 post0 entered0` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `i0`, `j` |-> `inst'`, `fuel` |-> `fuel0`, `t` |-> `post0`,
          `entered` |-> `entered0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := PG0;
                      bp_prov := entry_prov fn0 post0 G0;
                      bp_taint := entry_taint_vars fn0 post0 tn0;
                      bp_fn := fn0; bp_state := entered0 |>`]
          (SPEC_ALL lower_budget_path_block))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[call]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `setup_callee callee0 args0 pre0 = SOME cs0` >>
      rename1 `eval_operands ops0 pre0 = SOME args0` >>
      rename1 `active_inst fn0 inv0 pre0` >>
      rename1 `enters_block callee0 cs0 entered0` >>
      rename1 `decode_invoke inv0 = SOME (nm0,ops0)` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `nm` |-> `nm0`, `j` |-> `inst'`, `callee` |-> `callee0`,
          `cs` |-> `cs0`, `args` |-> `args0`, `ops` |-> `ops0`,
          `entered` |-> `entered0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := <| cf_fn := fn0; cf_inst := inv0;
                        cf_state := pre0; cf_params := PG0; cf_prov := G0;
                        cf_tvar := tn0.t_var |> :: stk0;
                      bp_params := MAP (op_prov G0) ops0;
                      bp_prov := FEMPTY; bp_taint := tn0 with t_var := FEMPTY;
                      bp_fn := callee0; bp_state := entered0 |>`]
          (INST [mk_var ("inv", ``:instruction``) |-> ``inv0:instruction``]
            (SPEC_ALL lower_budget_path_call)))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[ret]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := frame0::stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `bind_outputs _ _ _ = SOME post0` >>
      rename1 `step_inst fuel ctx0 inst pre0 = IntRet ret s_end` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `inst`, `j` |-> `inst'`, `fuel` |-> `fuel`, `f` |-> `frame0`,
          `stk` |-> `stk0`, `s'` |-> `post0`, `s_end` |-> `s_end`, `ret` |-> `ret`,
          `p` |-> `<| bp_stack := frame0::stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := frame0.cf_params;
                      bp_prov := DRESTRICT frame0.cf_prov
                        (COMPL (set frame0.cf_inst.inst_outputs));
                      bp_taint := tn0 with t_var := DRESTRICT frame0.cf_tvar
                        (COMPL (set frame0.cf_inst.inst_outputs));
                      bp_fn := frame0.cf_fn;
                      bp_state := post0 with vs_inst_idx :=
                        SUC frame0.cf_state.vs_inst_idx |>`]
          (SPEC_ALL lower_budget_path_ret))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED
Finalise lower_budget_frame_history_while

Theorem lower_budget_reachable_while_recorded:
  frame_reachable_while F Q vs C stk PG G tn fn i s /\ ~vs.vs_halted ==>
  ?p history marks.
    lower_budget_entry_point vs C p /\
    lower_budget_path F (D,lo,explicit,C) p history marks
      <|bp_stack := stk; bp_params := PG; bp_prov := G;
        bp_taint := tn; bp_fn := fn; bp_state := s|> /\
    EVERY (lower_event_obeys Q) history
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule lower_budget_frame_history_while >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`name`,`entry`,`lbl`,`entered`,`history`,`marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
     bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`, `history`, `marks`] >>
  simp[lower_budget_entry_point_def] >> metis_tac[]
QED

Theorem lower_budget_replay_next:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks q /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  EVERY (lower_event_obeys Q) actual /\
  LENGTH replay < LENGTH actual ==>
  ?ev marks next i.
    lower_budget_path F (D,lo,explicit,C) root (replay ++ [ev]) marks next /\
    active_inst q.bp_fn i q.bp_state /\ Q q.bp_prov q.bp_taint q.bp_fn i q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  qabbrev_tac `n = LENGTH (replay:lower_budget_event list)` >>
  qpat_assum `lower_budget_path F _ root actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `SUC n` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qx_choosel_then [`at_cut`, `marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `TAKE (SUC n) actual = TAKE n actual ++ [EL n actual]` by
    simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >>
  `lower_event_obeys Q (EL n actual)` by fs[EVERY_EL] >>
  qpat_x_assum `lower_budget_path F _ root (TAKE (SUC n) actual) marks at_cut`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [pairTheory.PAIR_EQ,
      GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] o
     ONCE_REWRITE_RULE [lower_budget_path_cases] o
     PURE_ONCE_REWRITE_RULE [ASSUME ``TAKE (SUC n) actual = TAKE n actual ++ [EL n actual]``]) >>
  gvs[SNOC_APPEND, lower_event_obeys_def] >>
  `LENGTH (TAKE n actual) = LENGTH (replay:lower_budget_event list)` by
    simp[LENGTH_TAKE, Abbr `n`] >>
  drule_all_then (assume_tac o CONJUNCT1) lower_budget_path_cursor_sync >>
  gvs[] >>
  qpat_assum `_ = EL n actual` (fn eq =>
    qpat_assum `lower_budget_event_CASE (EL n actual) _ _ _`
      (assume_tac o SIMP_RULE (srw_ss()) [] o PURE_ONCE_REWRITE_RULE [GSYM eq])) >>
  qexists_tac `EL n actual` >>
  qpat_assum `_ = EL n actual` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `Abbrev (n = _)`
    (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th])
  >- (irule_at (Pos hd) lower_budget_path_next >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_block >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_call >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_ret >> simp[] >> metis_tac[])
QED

Theorem inl_budget_replay_guard:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay < LENGTH actual /\ EVERY (lower_event_obeys Q) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  Q point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  `MEM point.bp_fn C.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
  drule_all lower_budget_replay_next >> strip_tac >>
  metis_tac[active_inst_block_lookup,optionTheory.SOME_11]
QED

Theorem inl_budget_replay_alloca_reach:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay <= LENGTH actual /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  guarded_frame_reachable vs C point.bp_stack point.bp_params
    point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  qpat_assum `lower_budget_path F _ root actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `LENGTH (replay:lower_budget_event list)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`prefix_point`, `marks`] strip_assume_tac) >>
  `prefix_point = point` by
    (irule (cj 1 lower_budget_path_cursor_sync) >>
     qexistsl_tac [`D`,`D`,`F`,`F`,`C`,`explicit`,`explicit`,
       `TAKE (LENGTH (replay:lower_budget_event list)) actual`,`replay`,
       `lo`,`lo`,`marks`,`rmarks`,`root`] >>
     simp[LENGTH_TAKE]) >>
  qpat_x_assum `prefix_point = point` SUBST_ALL_TAC >>
  irule inl_frame_reachable_while_guarded >> simp[] >>
  qexists_tac `\G tn fn i s. inliner_allocation_fits vs C i s` >> simp[] >>
  qpat_assum `lower_budget_path F _ root (TAKE _ actual) marks point`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_reachable_while)) >>
  disch_then (qspecl_then [`D`,`lo`,`explicit`,`C`,
    `\G tn fn i s. inliner_allocation_fits vs C i s`,`vs`] mp_tac) >>
  simp[EVERY_TAKE] >> metis_tac[lower_budget_entry_point_reachable_while]
QED

Theorem inl_budget_replay_allocation_fit:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay < LENGTH actual /\
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  active_inst point.bp_fn i point.bp_state ==>
  inliner_allocation_fits vs C i point.bp_state /\
  point.bp_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `LENGTH (replay:lower_budget_event list) <= LENGTH actual` by decide_tac >>
  drule_all_then assume_tac inl_budget_replay_alloca_reach >>
  drule_then strip_assume_tac inl_reach_guarded_frontier >> simp[] >>
  mp_tac (BETA_RULE (Q.INST
    [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s`]
    (SPEC_ALL inl_budget_replay_guard))) >>
  asm_rewrite_tac[]
QED

Theorem mapped_operand_taint_ok:
  taint_ok fn tn inst s ==>
  ti.inst_operands = MAP (ren : operand -> operand) inst.inst_operands ==>
  inst.inst_opcode = ti.inst_opcode /\
  (!op. MEM op inst.inst_operands ==> op_taint ttn (ren op) SUBSET op_taint tn op) /\
  (!b. inst.inst_opcode = MUL /\ MEM b inst.inst_operands /\ op_taint tn b = {} ==>
       eval_operand (ren b) t = eval_operand b s) /\
  MEM top ti.inst_operands /\ op_taint ttn top <> {} ==>
  ti.inst_opcode = ASSIGN \/
  (ti.inst_opcode = MUL /\
   ?b. (ti.inst_operands = [top; b] \/ ti.inst_operands = [b; top]) /\
       op_taint ttn b = {} /\
       (eval_operand b t = SOME 0w \/ eval_operand b t = SOME 1w)) \/
  ((ti.inst_opcode = SHL \/ ti.inst_opcode = SHR \/ ti.inst_opcode = SAR) /\
   ?n. ti.inst_operands = [n; top] /\ op_taint ttn n = {}) \/
  ((ti.inst_opcode = MSTORE \/ ti.inst_opcode = SSTORE \/
    ti.inst_opcode = TSTORE \/ ti.inst_opcode = ISTORE) /\
   ?a. ti.inst_operands = [a; top] /\ op_taint ttn a = {})
Proof
  ntac 2 disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[MEM_MAP, taint_ok_def] >>
  rename1 `MEM op inst.inst_operands` >>
  `op_taint tn op <> {}` by metis_tac[pred_setTheory.SUBSET_EMPTY] >>
  qpat_x_assum `!a. MEM a inst.inst_operands /\ op_taint tn a <> {} ==> _`
    (qspec_then `op` mp_tac) >> simp[] >>
  strip_tac >> gvs[pred_setTheory.SUBSET_EMPTY] >> metis_tac[pred_setTheory.SUBSET_EMPTY]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: functionInlinerSiteScalarStep.inl_site_scalar_first_prov_two.
Proof
  ACCEPT_TAC functionInlinerSiteScalarStepTheory.inl_site_scalar_first_prov_two
QED
*)
Theorem scalar_first_prov_two:
  inl_reach_prov sites dyn (op_prov H a) (op_prov G a) (op_prov tG a') /\
  inl_reach_prov sites dyn (op_prov H b) (op_prov G b) (op_prov tG b') /\
  (op_prov G a = NONE ==> op_prov H a = NONE) /\
  (op_prov H b = NONE /\ op_prov G b = NONE \/
   op_prov H a = NONE /\ op_prov G a = NONE) ==>
  inl_reach_prov sites dyn (first_prov H [a;b]) (first_prov G [a;b]) (first_prov tG [a';b'])
Proof
  ACCEPT_TAC functionInlinerSiteScalarStepTheory.scalar_first_prov_two
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: functionInlinerSiteScalarStep.inl_site_scalar_masked_taint.
Proof
  ACCEPT_TAC functionInlinerSiteScalarStepTheory.inl_site_scalar_masked_taint
QED
*)
Theorem scalar_masked_taint:
  inl_scalar_masked i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\
  eval_operand a s = SOME x /\ eval_operand b s = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w /\
  op_taint tt a' SUBSET op_taint tn a /\ op_taint tt b' SUBSET op_taint tn b ==>
  out_taint tt j t SUBSET out_taint tn i s
Proof
  ACCEPT_TAC functionInlinerSiteScalarStepTheory.scalar_masked_taint
QED

Theorem inliner_ptr_row_at_o1[simp]:
  inliner_ptr_row_at ShapeO1 C =
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C))
Proof
  simp[inliner_ptr_row_at_def, inliner_fn_row_def, EVERY_MEM]
QED

Theorem inl_boundary_live_affine_at:
  frame_reachable F vs C stk PG G tn fn i s /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\
  step_inst_base i s = OK post /\ taint_ok fn tn i s /\
  f.if_fn = fn /\ inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov ==>
  inl_restore_live_affine f t i
Proof
  strip_tac >> PURE_REWRITE_TAC [inl_restore_live_affine_def] >>
  qx_genl_tac [`lhs`,`rhs`] >> strip_tac >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[MEM] >>
  drule_all_then strip_assume_tac inl_binary_step_operands >>
  `a = lhs /\ b = rhs` by metis_tac[listTheory.CONS_11] >>
  `op_prov G rhs = NONE \/ i.inst_opcode = ADD /\ op_prov G lhs = NONE` by
    (irule inl_fit_affine_prov_at >> simp[] >>
     qexistsl_tac [`C`,`P`,`PG`,`fn`,`row_shape`,`s`,`stk`,`tn`,`vs`] >> simp[]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `!op word. MEM op i.inst_operands /\ op_prov G op = NONE /\
             eval_operand op s = SOME word ==>
    op_prov f.if_prov op = NONE /\
    eval_operand (inl_map_operand f.if_var op) t = SOME word` suffices_by
    (strip_tac >> fs[] >> metis_tac[]) >>
  rpt strip_tac >>
  `op_prov f.if_prov op = NONE /\
   op_taint (tn with t_var := f.if_tvar) op = op_taint tn op` by
    (Cases_on `op` >> simp[op_prov_def,op_taint_def] >>
     rename1 `MEM (Var operand_name) i.inst_operands` >>
     `operand_name NOTIN discarded` by metis_tac[] >>
     qpat_assum `inl_frame_projection discarded f s G H tn.t_var`
       (strip_assume_tac o REWRITE_RULE [inl_frame_projection_def]) >>
     gvs[op_prov_def,FLOOKUP_DRESTRICT,inl_decode_mask_tvar_unmasked]) >>
  `!v. op = Var v ==> ~retpc_var f.if_fn v` by
    (gen_tac >> disch_then SUBST_ALL_TAC >> irule inl_fit_regular_operand_non_retpc >> simp[] >>
     qexistsl_tac [`i`,`s`] >> fs[MEM]) >>
  `op_taint tn op = {}` by
    (irule (INST_TYPE [alpha |-> ``:ir_function``]
       frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion) >>
     qexistsl_tac [`fn`,`i`,`s`] >> asm_rewrite_tac[] >>
     qpat_assum `MEM i.inst_opcode [ADD;SUB]` mp_tac >>
     simp[] >> strip_tac >> gvs[]) >>
  `op_prov f.if_occ op = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
     simp[occurrence_param_ok_def]) >>
  mp_tac (Q.INST [`a` |-> `op`, `tn` |-> `tn with t_var := f.if_tvar`,
      `clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`, `x` |-> `word`]
    (SPEC_ALL inl_fit_eval_unmasked_mapped)) >>
  simp[inl_R_var_taint,inl_value_agree_bounded_def,inl_value_agree_def] >>
  metis_tac[word_agree_except_empty]
QED
