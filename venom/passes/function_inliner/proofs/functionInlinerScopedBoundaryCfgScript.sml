Theory functionInlinerScopedBoundaryCfg
Ancestors
  functionInlinerScopedBoundaryReplay functionInlinerRestoreLive
  functionInlinerRestoreDiscipline relation functionInlinerSiteFitBlock
  frameRelocationGuardedValues cfgNormBase functionInlinerSiteFitOrdinarySupport
  unitShapeDefs functionInlinerSiteReplayReturnFrames functionInlinerSiteStep
  functionInlinerSiteShape frameRawProjection contextRawReachable
  lowerDloadPtrRawReachable contextActiveInstProps indexedLists rich_list
  o1LowerDloadOccurrence functionInlinerSiteRun functionInlinerSiteRel
  functionInlinerDecodeHeadroom frameOriginHistoryPreservation frameJointTransition
  frameExecutionPrefix ptrDiscipline contextCodegenRel venomExecSemantics venomInst
  venomState venomExecProofs venomWf finite_map pred_set list words

Theorem inl_first_cut_reassemble_value:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn j s' n owner U B HP H' /\
  inl_frame_projection (discarded' owner) f' s' G' H' tn'.t_var /\
  f'.if_fn = fn /\ f'.if_owner = owner /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\p. inl_available p.if_var p.if_state a'.ia_state) (f'::fs) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp ==>
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G' tn' fn j s' oms' om' hs' h')
    n owner U B HP H' f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`sites'` |-> `sites`, `dyn'` |-> `dyn`, `B'` |-> `B`]
    (SPEC_ALL inl_first_cut_reassemble_advance)) >>
  impl_tac >-
    (fs[inl_site_boundary_projected_def, SUBMAP_REFL] >>
     qpat_x_assum `inl_dynamic_geometry _ _ s a.ia_state` mp_tac >>
     PURE_REWRITE_TAC [inl_dynamic_geometry_def] >> simp[] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_first_cut_phis_projection:
  !is s post f G H tn discarded.
    eval_phis s is = OK post /\
    inl_frame_projection discarded f s G H tn.t_var /\
    (!j v. MEM j is /\ j.inst_opcode = PHI /\ v IN discarded ==>
      ~MEM (Var v) j.inst_operands) ==>
    inl_frame_projection (discarded DIFF origin_phi_writes is)
      (f with <|if_state := post;
        if_prov := phis_prov s.vs_prev_bb f.if_prov is;
        if_occ := phis_prov s.vs_prev_bb f.if_occ is;
        if_tvar := phis_taint s.vs_prev_bb (tn with t_var := f.if_tvar) is|>)
      post (phis_prov s.vs_prev_bb G is) (phis_prov s.vs_prev_bb H is)
      (phis_taint s.vs_prev_bb tn is)
Proof
  Induct
  >- simp[eval_phis_def, phis_prov_def, phis_taint_def,
       origin_phi_writes_def, inl_frame_projection_def] >>
  rpt gen_tac >>
  Cases_on `h.inst_opcode <> PHI`
  >- simp[eval_phis_def, phis_prov_def, phis_taint_def, origin_phi_writes_def,
          inl_frame_projection_def] >>
  simp[eval_phis_def, phis_prov_def, phis_taint_def, origin_phi_writes_def,
       AllCaseEqs()] >>
  strip_tac >>
  gvs[] >>
  rename1 `eval_one_phi s h = SOME (out,val)` >>
  rename1 `eval_phis s is = OK tail` >>
  `?prev op. s.vs_prev_bb = SOME prev /\ h.inst_outputs = [out] /\
    resolve_phi prev h.inst_operands = SOME op` by
    fs[eval_one_phi_def, AllCaseEqs()] >>
  `MEM op h.inst_operands` by metis_tac[resolve_phi_MEM_el] >>
  `inl_frame_projection discarded f s G H tn.t_var` by simp[inl_frame_projection_def] >>
  `!v. v IN discarded ==> ~MEM (Var v) h.inst_operands` by metis_tac[MEM] >>
  mp_tac (Q.INST [`i` |-> `h`, `tv` |-> `tn.t_var`]
    (SPEC_ALL inl_first_cut_projected_operands)) >> simp[] >>
  disch_then (qspec_then `op` strip_assume_tac) >>
  `phi_prov (SOME prev) f.if_prov h = phi_prov (SOME prev) G h /\
    phi_prov (SOME prev) f.if_occ h = phi_prov (SOME prev) H h /\
    phi_taint (SOME prev) (tn with t_var := f.if_tvar) h = phi_taint (SOME prev) tn h` by
    (Cases_on `op` >> fs[phi_prov_def, phi_taint_def, op_taint_def]) >>
  qpat_x_assum `!s post f G H tn discarded. _`
    (qspecl_then [`s`,`tail`,`f`,`G`,`H`,`tn`,`discarded`] mp_tac) >>
  impl_tac >- metis_tac[MEM] >>
  simp[inl_frame_projection_def, origin_phi_writes_def, set_prov_def, set_var_taint_def] >>
  strip_tac >>
  `discarded DIFF (out INSERT origin_phi_writes is) =
    (discarded DIFF origin_phi_writes is) DELETE out` by (simp[EXTENSION] >> metis_tac[]) >>
  Cases_on `phi_prov (SOME prev) G h` >> Cases_on `phi_prov (SOME prev) H h` >>
  simp[inl_decode_mask_tvar_def, update_var_def, FLOOKUP_EXT, FUN_EQ_THM,
    FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, FLOOKUP_FUNION, FLOOKUP_FUN_FMAP] >>
  rpt conj_tac >> gen_tac >> rpt (COND_CASES_TAC >> fs[])
QED

Theorem inl_first_cut_replay_branch:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (!v j. v IN discarded owner /\ MEM j (fn_insts fn) /\ j.inst_opcode = PHI ==>
    ~MEM (Var v) j.inst_operands) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q' ==>
  ?f' a' t.
    MEM i.inst_opcode [JMP;JNZ] /\
    is_terminator a.ia_inst.inst_opcode /\
    a.ia_inst.inst_opcode = i.inst_opcode /\
    step_inst 0 C' a.ia_inst a.ia_state = OK t /\ ~t.vs_halted /\
    enters_block a.ia_fn t a'.ia_state /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state.vs_params = a.ia_state.vs_params /\
    a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF origin_entry_writes fn sp
                else discarded serial)
      vs C C' lo D site q' n owner U B HP (entry_prov fn sp H)
      f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  rename1 `enters_block fn sp sn` >>
  rename1 `active_inst fn next sn` >>
  drule_all inl_first_cut_projected_names >> strip_tac >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `raw_reachable vs C fn i s` by
    (drule_all_then ACCEPT_TAC frameRawProjectionTheory.frame_reachable_raw) >>
  drule_all inl_fit_block_shape >> strip_tac >>
  `inst_shape_ok i` by (fs[EVERY_MEM] >> metis_tac[active_inst_mem_fn_insts]) >>
  drule_all inl_fit_branch_opcode >>
  disch_then (qspec_then `vs` (assume_tac o CONJUNCT1)) >>
  drule inl_R_vars_labels >> strip_tac >>
  `!op x. i.inst_opcode = JNZ /\ MEM op i.inst_operands /\
     eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`omitted` |-> `discarded owner`, `t` |-> `a.ia_state`]
       (SPEC_ALL inl_first_cut_branch_alloc_eval)) >>
     simp[] >> metis_tac[]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
   step_inst fuel C i f.if_state = OK sp /\ enters_block f.if_fn sp sn` by simp[] >>
  `a.ia_inst.inst_opcode = i.inst_opcode` by
    (`i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
      ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
       fs[is_param_opcode_def] >>
     drule_all inl_fit_branch_fetch >> simp[]) >>
  mp_tac (Q.INST [`ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_fit_match_jump)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `?bb post. lookup_block l f.if_fn.fn_blocks = SOME bb /\
     eval_phis sp bb.bb_instructions = OK post /\
     sn = post with vs_inst_idx := phi_prefix_length bb.bb_instructions` by
    (qpat_assum `enters_block f.if_fn sp sn` (mp_tac o REWRITE_RULE [enters_block_def]) >>
     simp[enters_block_def, jump_to_def] >> metis_tac[]) >>
  `EVERY (\j. MEM j (fn_insts f.if_fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) j.inst_operands))
       bb.bb_instructions` by
    (simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     rename1 `MEM u bb.bb_instructions` >>
     `MEM u (fn_insts fn)` by
       (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> qexists_tac `bb` >>
        simp[] >> metis_tac[lookup_block_MEM]) >>
     qpat_assum `EVERY _ (fn_insts fn)` (mp_tac o Q.SPEC `u` o REWRITE_RULE[EVERY_MEM]) >>
     simp[] >> metis_tac[inst_wf_phi_well_formed]) >>
  qabbrev_tac `masked = tn with t_var := f.if_tvar` >>
  `?target.
    enters_block a.ia_fn t target /\
    inl_site_frame_position site (inl_fit_block_frame f sp bb masked sn) fs
      (a with ia_state := target) /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site)
      (inl_fit_block_frame f sp bb masked sn::fs) target /\
    EVERY (\g. inl_available g.if_var g.if_state target)
      (inl_fit_block_frame f sp bb masked sn::fs)` by
    (mp_tac (Q.INST [`tn` |-> `masked`, `ids` |-> `inl_site_clone_ids site`]
       (SPEC_ALL inl_fit_block_post)) >>
     impl_tac >- simp[Abbr`masked`, inl_R_var_taint] >>
     simp[Abbr`masked`, inl_R_var_taint]) >>
  `~t.vs_halted` by simp[] >>
  drule_all inl_fit_block_act >> strip_tac >>
  qabbrev_tac `f' = inl_fit_block_frame f sp bb masked sn` >>
  `sn.vs_params = s.vs_params /\ sn.vs_fmp = s.vs_fmp /\
   a'.ia_state.vs_params = a.ia_state.vs_params /\ a'.ia_state.vs_fmp = a.ia_state.vs_fmp` by
    (qpat_assum `enters_block fn sp sn` (mp_tac o MATCH_MP inl_replay_enter_fields) >>
     qpat_assum `enters_block a.ia_fn t target` (mp_tac o MATCH_MP inl_replay_enter_fields) >>
     simp[jump_to_def]) >>
  `lookup_block sp.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `f.if_fn = fn` (fn eq =>
       qpat_assum `lookup_block l f.if_fn.fn_blocks = SOME bb`
         (mp_tac o REWRITE_RULE [eq])) >> simp[jump_to_def]) >>
  `!j v. MEM j bb.bb_instructions /\ j.inst_opcode = PHI /\ v IN discarded owner ==>
      ~MEM (Var v) j.inst_operands` by (fs[EVERY_MEM] >> metis_tac[]) >>
  suspend "entry"
QED

Resume inl_first_cut_replay_branch[entry]:
  `inl_frame_projection (discarded owner) (f with if_state := sp) sp G H tn.t_var` by
    fs[inl_frame_projection_def, jump_to_def, inl_decode_mask_tvar_def] >>
  mp_tac (Q.SPECL [`bb.bb_instructions`,`sp`,`post`,`f with if_state := sp`,
    `G`,`H`,`tn`,`discarded (owner:num)`] inl_first_cut_phis_projection) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >> metis_tac[]) >>
  simp[inl_frame_projection_def] >> strip_tac >>
  `inl_frame_projection (discarded owner DIFF origin_entry_writes fn sp) f' sn
    (entry_prov fn sp G) (entry_prov fn sp H) (entry_taint_vars fn sp tn).t_var` by
    (fs[inl_frame_projection_def, Abbr`f'`, inl_fit_block_frame_def, Abbr`masked`,
       origin_entry_writes_def, entry_prov_def, entry_taint_vars_def, inl_decode_mask_tvar_def,
       jump_to_def] >>
     qpat_assum `f.if_prov = _` (fn hp =>
       qpat_assum `f.if_occ = _` (fn ho =>
         qpat_assum `f.if_tvar = _` (fn ht =>
           qpat_assum `sp = _` (fn sj =>
             qpat_assum `f.if_state = s` (fn st =>
               qpat_assum `phis_prov _ f.if_prov _ = _` (mp_tac o REWRITE_RULE [hp]) >>
               qpat_assum `phis_prov _ f.if_occ _ = _` (mp_tac o REWRITE_RULE [ho]) >>
               qpat_assum `phis_taint _ (tn with t_var := f.if_tvar) _ = _`
                 (mp_tac o SIMP_RULE (srw_ss()) [ht,sj,st,jump_to_def])))))) >>
     simp[]) >>
  `f'.if_fn = fn /\ f'.if_owner = owner` by simp[Abbr`f'`, inl_fit_block_frame_def] >>
  `inl_R lo D (entry_taint_vars fn sp tn) sites dyn (inl_site_clone_ids site)
    (f'::fs) a'.ia_state` by fs[entry_taint_vars_def, inl_R_var_taint] >>
  `occ_frame_reachable vs C stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn)
    fn next sn n owner U B HP (entry_prov fn sp H)` by
    (irule occ_frame_reachable_block >> metis_tac[]) >>
  `!u. MEM u U ==> u.of_owner <> owner` by
    (fs[occurrence_annotation_ok_def, MEM_MAP] >> metis_tac[]) >>
  qexistsl_tac [`f'`,`a'`] >>
  `~a.ia_state.vs_halted` by
    (qpat_assum `t = jump_to _ _` (fn eq =>
       qpat_assum `~t.vs_halted`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq,jump_to_def]))) >>
  `enters_block a.ia_fn (jump_to (if fs = [] then l else STRCAT site.site_prefix l)
      a.ia_state) target` by
    (qpat_assum `t = jump_to _ _` (fn eq =>
       qpat_assum `enters_block a.ia_fn t target` (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  simp[] >>
  mp_tac (Q.INST [`G'` |-> `entry_prov fn sp G`, `H'` |-> `entry_prov fn sp H`,
     `tn'` |-> `entry_taint_vars fn sp tn`, `j` |-> `next`, `s'` |-> `sn`,
     `oms'` |-> `oms`, `hs'` |-> `hs`, `om'` |-> `origin_entry fn sp om`,
     `h'` |-> `h ++ [OriginBlock fuel sp; OriginObserve
        (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) next sn)]`,
     `discarded'` |-> `\serial:num. if serial = owner
       then discarded owner DIFF origin_entry_writes fn sp else discarded serial`]
    (SPEC_ALL inl_first_cut_reassemble_value)) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> asm_rewrite_tac[] >>
    simp[]) >> simp[]
QED

Finalise inl_first_cut_replay_branch

Theorem inl_boundary_unwritten_phi_prefix:
  lookup_block lbl fn.fn_blocks = SOME bb /\ bb_well_formed bb /\
  phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
  v NOTIN origin_phi_writes bb.bb_instructions ==>
  RTC (inl_restore_unwritten_edge fn v) (lbl,0) (lbl,phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >> irule inl_restore_unwritten_interval_path >> simp[] >>
  simp[inl_restore_unwritten_interval_def] >>
  rpt strip_tac >>
  rename1 `k < phi_prefix_length bb.bb_instructions` >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  metis_tac[frameOriginHistoryCompletedWritesTheory.origin_phi_writes_index]
QED

Theorem inl_boundary_same_frame_position_maps:
  inl_site_frame_position site f fs a /\ inl_site_frame_position site g fs b ==>
  f.if_var = g.if_var /\ f.if_alloca_id = g.if_alloca_id
Proof
  Cases_on `fs` >> simp[inl_site_frame_position_def]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  strip_tac >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `MEM a.ia_fn C'.ctx_functions /\ active_inst a.ia_fn a.ia_inst a.ia_state` by
    (qpat_assum `inl_at_activation _ _ _` (strip_assume_tac o REWRITE_RULE [inl_at_activation_def]) >>
     conj_tac >- metis_tac[inl_pending_context_reachable, raw_reachable_members] >>
     metis_tac[execution_prefix_active]) >>
  `get_instruction bb k = SOME i` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  simp[inl_restore_live_cut_def]
QED
*)
(* TEMPORARILY CHEATED - verbatim replay failed.
   The final goal still asks for source-function membership in the reachable context.
Proof
  strip_tac >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `MEM a.ia_fn C'.ctx_functions /\ active_inst a.ia_fn a.ia_inst a.ia_state` by
    (qpat_assum `inl_at_activation _ _ _` (strip_assume_tac o REWRITE_RULE [inl_at_activation_def]) >>
     conj_tac >- metis_tac[inl_pending_context_reachable, raw_reachable_members] >>
     metis_tac[execution_prefix_active]) >>
  `get_instruction bb k = SOME i` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  simp[inl_restore_live_cut_def]
QED
*)
Theorem inl_boundary_live_cut:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  MEM fn (reachable_ctx C).ctx_functions /\ wf_function fn /\ active_inst fn i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ s.vs_inst_idx = k ==>
  inl_restore_live_cut C C' site fs bb k f a i
Proof
  cheat
QED

Theorem inl_boundary_live_value_frame:
  inl_site_frame_position site f fs a /\ inl_site_frame_position site g fs na /\
  g.if_fn = f.if_fn /\ g.if_owner = f.if_owner /\
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g (next_inst post)
    (step_prov PG G i post) (occurrence_step f.if_owner HP H i post) (step_taint i s post tn).t_var ==>
  g with if_tvar := tv =
  f with <|if_state := next_inst post;
    if_prov := step_prov PG f.if_prov i post;
    if_occ := occurrence_step f.if_owner HP f.if_occ i post;
    if_tvar := tv|>
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`b` |-> `na`] (SPEC_ALL inl_boundary_same_frame_position_maps)) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (SPEC_ALL inl_boundary_effect_projection) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `inl_frame_projection (discarded DIFF _) g _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  PURE_REWRITE_TAC [inl_frame_projection_def, inl_frame_accessors] >>
  qpat_assum `inl_frame_projection discarded f s _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  simp[inl_frame_component_equality]
QED

Theorem inl_boundary_live_affine:
  frame_reachable F vs C stk PG G tn fn i s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\
  step_inst_base i s = OK post /\ taint_ok fn tn i s /\
  f.if_fn = fn /\ inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov ==>
  inl_restore_live_affine f t i
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp_tac (srw_ss()) [inl_restore_live_affine_def] >>
  qx_genl_tac [`lhs`,`rhs`] >> strip_tac >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[MEM] >>
  drule_all_then strip_assume_tac inl_binary_step_operands >>
  qpat_x_assum `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\
    op_taint (tn with t_var := f.if_tvar) op = op_taint tn op` by
    (mp_tac (Q.INST [`tv` |-> `tn.t_var`] (SPEC_ALL inl_first_cut_projected_operands)) >>
     simp[] >> disch_then (fn th => gen_tac >> assume_tac (Q.SPEC `op` th)) >>
     disch_tac >> Cases_on `op` >> fs[op_taint_def]) >>
  `!op. MEM op i.inst_operands /\ op_prov f.if_prov op = NONE ==>
    eval_operand op f.if_state = eval_operand (inl_map_operand f.if_var op) t` by
    (rpt strip_tac >>
     `!v. op = Var v ==> ~retpc_var f.if_fn v` by
       (gen_tac >> disch_then SUBST_ALL_TAC >>
        irule inl_fit_regular_operand_non_retpc >> simp[] >>
        qexistsl_tac [`i`,`s`] >> fs[MEM]) >>
     `op_taint tn op = {}` by
       (irule (INST_TYPE [alpha |-> ``:ir_function``] frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion) >>
        qexistsl_tac [`fn`,`i`,`s`] >>
        fs[MEM]) >>
     `op_prov f.if_occ op = NONE` by
       (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `G` |-> `f.if_prov`,
          `H` |-> `f.if_occ`] (SPEC_ALL occurrence_op_erasure)) >>
        simp[occurrence_param_ok_def]) >>
     `IS_SOME (eval_operand op s)` by
       (qpat_x_assum `MEM op i.inst_operands` mp_tac >> simp_tac (srw_ss()) [] >> fs[MEM] >> strip_tac >> gvs[]) >>
     Cases_on `eval_operand op s` >> fs[] >>
     rename1 `eval_operand op s = SOME word` >>
     mp_tac (Q.INST [`a` |-> `op`, `tn` |-> `tn with t_var := f.if_tvar`,
         `clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`, `x` |-> `word`]
       (SPEC_ALL inl_fit_eval_unmasked_mapped)) >>
     impl_tac >- fs[inl_R_var_taint] >>
     simp[inl_value_agree_bounded_def, inl_value_agree_def] >>
     strip_tac >> fs[] >> metis_tac[word_agree_except_empty]) >>
  mp_tac (Q.INST [`a` |-> `lhs`, `b` |-> `rhs`] (SPEC_ALL inl_fit_affine_prov)) >>
  impl_tac >- (simp[MEM] >> metis_tac[listTheory.CONS_11]) >>
  `op_prov f.if_prov lhs = op_prov G lhs /\ op_prov f.if_prov rhs = op_prov G rhs` by (fs[MEM] >> metis_tac[]) >>
  rpt strip_tac >> fs[MEM] >> metis_tac[]
QED

Theorem inl_boundary_live_ordinary_edge:
  inl_restore_live_cut C C' site fs bb j f a i /\
  inl_restore_inside ob k mids cb r bb j /\
  ~is_terminator i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE;DALLOCA;SETFMP] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  inl_restore_live_affine f a.ia_state i /\
  g with if_tvar := tv = f with <|if_state := next_inst sp;
    if_prov := step_prov PG f.if_prov i sp;
    if_occ := occurrence_step f.if_owner HP f.if_occ i sp; if_tvar := tv|> /\
  na.ia_state = next_inst tp ==>
  ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `tv' = (step_taint i f.if_state sp (entry_taint with t_var := live_tv)).t_var` >>
  qpat_x_assum `g with if_tvar := tv = _` (fn eq =>
    assume_tac (AP_TERM ``\h:inl_frame. h with if_tvar := tv'`` eq |> SIMP_RULE (srw_ss()) [])) >>
  qexists_tac `tv'` >> simp_tac (srw_ss()) [inl_restore_live_step_def] >>
  qexistsl_tac [`bb`,`j`,`i`,`a`,`sp`,`tp`] >>
  simp[inl_restore_live_affine_def, inl_restore_live_cut_def, inl_effect_outputs_def, Abbr `tv'`] >>
  Cases_on `fs` >> gvs[inl_restore_live_affine_def, inl_restore_live_cut_def,
    inl_effect_outputs_def, inl_site_frame_position_def] >>
  Cases_on `f.if_fn = site.site_caller` >> gvs[]
QED

Triviality inl_boundary_live_branch_frame:
  inl_site_frame_position site f fs a /\ inl_site_frame_position site g fs na /\
  f.if_fn = fn /\ g.if_fn = fn /\ f.if_owner = g.if_owner /\
  lookup_block sp.vs_current_bb fn.fn_blocks = SOME dst /\
  phi_prefix_length dst.bb_instructions = 0 /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF origin_entry_writes fn sp) g sn
    (entry_prov fn sp G) (entry_prov fn sp H) (entry_taint_vars fn sp tn).t_var ==>
  g with if_tvar := tv = f with <|if_state := sn;
    if_occ := entry_prov fn sp f.if_occ; if_prov := entry_prov fn sp f.if_prov;
    if_tvar := tv|> /\
  origin_entry_writes fn sp = {} /\
  !live_tv. (entry_taint_vars fn sp (entry_taint with t_var := live_tv)).t_var = live_tv
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`b` |-> `na`] (SPEC_ALL inl_boundary_same_frame_position_maps)) >>
  impl_tac >- simp[] >> strip_tac >>
  Cases_on `dst.bb_instructions` >>
  gvs[inl_frame_projection_def, inl_frame_component_equality, origin_entry_writes_def,
    entry_prov_def, entry_taint_vars_def, phi_prefix_length_def, phis_prov_def,
    phis_taint_def, origin_phi_writes_def] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[]
QED

Triviality inl_boundary_frame_position_tvar:
  inl_site_frame_position site (f with if_tvar := tv) fs a <=>
  inl_site_frame_position site f fs a
Proof
  Cases_on `fs` >> simp[inl_site_frame_position_def]
QED

Theorem inl_boundary_live_cut_tvar:
  inl_restore_live_cut C C' site fs bb j (f with if_tvar := tv) a i <=>
  inl_restore_live_cut C C' site fs bb j f a i
Proof
  simp[inl_restore_live_cut_def, inl_boundary_frame_position_tvar]
QED

Theorem inl_boundary_live_block_edge:
  inl_restore_live_cut C C' site fs bb j f a i /\
  inl_restore_inside ob k mids cb r bb j /\
  is_terminator i.inst_opcode /\ MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_effect_outputs f fs i a.ia_inst /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  ~sp.vs_halted /\ ~tp.vs_halted /\
  extend_restore_ok f.if_fn.fn_blocks ob k mids cb r /\
  ob <> cb /\ (MEM dst mids \/ dst = cb) /\
  lookup_block sp.vs_current_bb f.if_fn.fn_blocks = SOME dst /\
  enters_block f.if_fn sp sn /\ enters_block a.ia_fn tp na.ia_state /\
  a.ia_fn = na.ia_fn /\ inl_site_frame_position site g fs na /\
  f.if_fn = fn /\ g.if_fn = fn /\ f.if_owner = g.if_owner /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF origin_entry_writes fn sp) g sn
    (entry_prov fn sp G) (entry_prov fn sp H) (entry_taint_vars fn sp tn).t_var ==>
  inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := live_tv,na.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `phi_prefix_length dst.bb_instructions = 0` by
    (mp_tac (Q.INST [`opening` |-> `ob`, `a` |-> `k`, `closing` |-> `cb`]
       (SPEC_ALL inl_restore_branch_source_phi)) >> fs[]) >>
  `inl_site_frame_position site f fs a` by fs[inl_restore_live_cut_def] >>
  mp_tac (Q.INST [`tv` |-> `live_tv`] (SPEC_ALL inl_boundary_live_branch_frame)) >>
  impl_tac >- (rpt conj_tac >> fs[]) >> strip_tac >>
  simp_tac (srw_ss()) [inl_restore_live_step_def] >>
  qexistsl_tac [`bb`,`j`,`i`,`a`,`sp`,`tp`] >>
  `inl_site_frame_position site (g with if_tvar := live_tv) fs
    (a with ia_state := na.ia_state)` by
    (simp[inl_boundary_frame_position_tvar] >>
     Cases_on `fs` >> gvs[inl_site_frame_position_def] >>
     Cases_on `g.if_fn = site.site_caller` >> gvs[]) >>
  fs[inl_boundary_live_cut_tvar, inl_effect_outputs_def, MEM] >>
  qexists_tac `sn` >> fs[]
QED
