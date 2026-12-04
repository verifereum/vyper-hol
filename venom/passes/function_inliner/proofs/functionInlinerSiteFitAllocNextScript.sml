Theory functionInlinerSiteFitAllocNext
Ancestors
  functionInlinerSiteFitBoundary functionInlinerSiteFitVarSupport functionInlinerSiteFitStatic
  functionInlinerSiteFitAllocGeometry functionInlinerSiteFitHistory functionInlinerSiteFitAvailability
  functionInlinerSiteShape unitTransformDefs functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteRel functionInlinerSiteGuard functionInlinerSiteInv
  functionInlinerContract o1LowerDloadJointGeometry o1LowerDloadJointRelation o1LowerDloadOccurrence
  frameExecutionPrefix frameJointTransition frameRawProjection contextRawReachable
  allocaCacheProps ctxLookupAgree ctxLookupAgreeHelpers o1PassContract
  lowerDloadPtrRawReachable venomExecProofs contextCodegenRelProps contextCodegenRel
  ptrDiscipline venomInstProofs venomInstProofs1 venomWf venomExecSemantics
  venomLayout venomInst venomState string finite_map pred_set words list

(* Allocation does not cross a phi prefix within the same basic block. *)
Triviality inl_fit_after_nonphi:
  wf_function fn /\ active_inst fn i s /\
  active_inst fn j (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
  s'.vs_current_bb = s.vs_current_bb /\ i.inst_opcode <> PHI ==>
  j.inst_opcode <> PHI
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac active_inst_block_lookup >> gvs[] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  fs[bb_well_formed_def, get_instruction_def, AllCaseEqs()] >>
  first_x_assum (qspecl_then [`s.vs_inst_idx`, `SUC s.vs_inst_idx`] mp_tac) >>
  simp[]
QED

(* Carry the exact pending context across one instruction in this activation. *)
Theorem inl_fit_value_next_position:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~is_terminator i.inst_opcode /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  (fs = [] ==> a.ia_inst = i) /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> PHI /\ step_inst fuel C i f.if_state = OK sp /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) ==>
  ?na. inl_at_activation vs C' na /\
    inl_site_frame_position site
      (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs na /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `sp.vs_current_bb = f.if_state.vs_current_bb /\
   tp.vs_current_bb = a.ia_state.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `ni.inst_opcode <> PHI` by metis_tac[inl_fit_after_nonphi] >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC f.if_state.vs_inst_idx` >>
  qabbrev_tac `t = a.ia_state` >>
  qabbrev_tac `tn = tp with vs_inst_idx := SUC t.vs_inst_idx` >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def, inl_at_activation_def] >>
      Cases_on `f.if_fn = site.site_caller` >> fs[]
      >- suspend "caller" >>
      `sn.vs_current_bb = tn.vs_current_bb /\ sn.vs_inst_idx = tn.vs_inst_idx` by
        simp[Abbr`sn`, Abbr`tn`] >>
      `active_inst f.if_fn ni tn` by (fs[active_inst_def] >> qexists_tac `bb'` >> simp[]) >>
      `execution_prefix C' f.if_fn a.ia_entry ni tn` by
        (qunabbrev_tac `tn` >> metis_tac[execution_prefix_next, execution_prefix_active]) >>
      qexists_tac `a with <|ia_inst := ni; ia_state := tn|>` >>
      simp[inl_site_frame_position_def, inl_at_activation_def]) >>
  fs[inl_site_frame_position_def, inl_at_activation_def] >>
  suspend "clone"
QED

Resume inl_fit_value_next_position[caller]:
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
  `~(f.if_state.vs_current_bb = site.site_block.bb_label /\
      f.if_state.vs_inst_idx = site.site_index)` by
    (strip_tac >> imp_res_tac active_inst_block_lookup >>
     fs[inl_site_layout_def, LET_THM] >> metis_tac[optionTheory.SOME_11]) >>
  fs[inl_site_layout_def, LET_THM] >>
  `?lbl. fn_entry_label site.site_callee = SOME lbl` by
    (fs[wf_function_def, fn_has_entry_def, fn_entry_label_def] >>
     Cases_on `site.site_callee.fn_blocks` >> fs[entry_block_def]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions` by decide_tac >>
  `?j. execution_prefix C' site.site_target a.ia_entry j tn /\
       inl_caller_pc site.site_block.bb_label site.site_index site.site_return sn tn` by
    (qunabbrev_tac `sn` >> qunabbrev_tac `tn` >>
     irule inl_site_caller_next >> simp[] >>
     conj_tac >- (qexistsl_tac [`b`, `site.site_callee`, `site.site_caller`,
       `ist`, `ist'`, `lbl`, `ni`, `id`] >> fs[] >> metis_tac[]) >>
     qexistsl_tac [`C`,`fuel`,`tfuel`,`i`] >> fs[] >> metis_tac[]) >>
  qexists_tac `a with <|ia_inst := j; ia_state := tn|>` >> simp[] >> metis_tac[]
QED

Resume inl_fit_value_next_position[clone]:
  `MEM f.if_state.vs_current_bb (fn_labels site.site_callee)` by
    (qpat_assum `active_inst f.if_fn i _`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  fs[inl_site_layout_def, LET_THM] >>
  `(EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE /\
    site.site_index < LENGTH site.site_block.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `~MEM t.vs_current_bb (fn_labels site.site_caller) /\
    t.vs_current_bb <> site.site_return` by
    (qpat_assum `!l. MEM l (fn_labels site.site_callee) ==> _`
       (drule_then strip_assume_tac) >> metis_tac[inl_clone_pc_def]) >>
  `?j. execution_prefix C' site.site_target a.ia_entry j tn /\
       inl_clone_pc site.site_prefix sn tn` by
    (qunabbrev_tac `sn` >> qunabbrev_tac `tn` >>
     irule inl_site_clone_next >> simp[] >>
     conj_tac >- (qexistsl_tac [`C`,`fuel`,`i`] >> simp[]) >>
     conj_tac >- (qexistsl_tac [`b`,`site.site_callee`,`site.site_caller`,
       `site.site_index`,`ist`,`ist'`,`ni`,`id`,`site.site_block`] >>
       fs[] >> metis_tac[]) >>
     qexistsl_tac [`tfuel`,`a.ia_inst`] >> simp[]) >>
  qexists_tac `a with <|ia_inst := j; ia_state := tn|>` >> simp[] >> metis_tac[]
QED

Finalise inl_fit_value_next_position

(* Advancing a child in its activation leaves the saved call chain intact.
   Older witnesses need not be rebuilt when the maps only grow. *)
Theorem inl_fit_saved_advance:
  !suspended child child' stk U.
    inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    child'.ia_fn = child.ia_fn /\ child'.ia_entry = child.ia_entry ==>
    inl_saved_activations vs C lo D site sites' dyn' child' stk U suspended
Proof
  Induct >> simp[inl_saved_activations_def] >>
  gen_tac >> PairCases_on `h` >> simp[inl_saved_activations_def] >> rpt strip_tac >>
  `inl_target_call C h2 child'` by fs[inl_target_call_def] >>
  `sites0 SUBMAP sites' /\ dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  qexistsl_tac [`cf`,`stk'`,`ofr`,`U'`,`tn`,`sites0`,`dyn0`] >> simp[] >>
  Cases_on `h1` >> fs[] >- metis_tac[] >>
  `t = []` by fs[inl_site_frame_position_def] >>
  fs[] >> metis_tac[]
QED

Triviality inl_fit_value_maps:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  inl_value_agree sites dyn h g mask x y ==>
  inl_value_agree sites' dyn' h g mask x y
Proof
  Cases_on `h` >-
    (Cases_on `g` >> simp[inl_value_agree_def] >>
     PairCases_on `x'` >> simp[inl_value_agree_def, SUBMAP_FLOOKUP_EQN] >> metis_tac[]) >>
  simp[inl_value_agree_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_def,
       SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED

Triviality inl_fit_param_maps:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  inl_param_values sites dyn HP PG src dst ==>
  inl_param_values sites' dyn' HP PG src dst
Proof
  simp[inl_param_values_def] >> metis_tac[inl_fit_value_maps]
QED

Triviality inl_fit_idx_relation:
  inl_R lo D tn sites dyn ids (f::fs) t ==>
  !si ti. inl_R lo D tn sites dyn ids
    ((f with if_state := f.if_state with vs_inst_idx := si)::fs)
    (t with vs_inst_idx := ti)
Proof
  strip_tac >> rpt gen_tac >> drule inl_R_set_pc >>
  disch_then (qspecl_then [`t.vs_prev_bb`,`ti`,`t.vs_current_bb`,
    `f.if_state.vs_prev_bb`,`si`,`f.if_state.vs_current_bb`] mp_tac) >>
  `!s:venom_state. !k. s with <|vs_prev_bb := s.vs_prev_bb;
       vs_current_bb := s.vs_current_bb; vs_inst_idx := k|> =
       s with vs_inst_idx := k` by simp[venom_state_component_equality] >>
  simp[]
QED

Triviality inl_fit_dyn_fresh:
  inl_dynamic_geometry fl dyn s t /\ z <> 0 ==>
  FLOOKUP dyn (w2n s.vs_fmp,z) = NONE
Proof
  simp[inl_dynamic_geometry_def] >> strip_tac >>
  Cases_on `FLOOKUP dyn (w2n s.vs_fmp,z)` >> simp[] >>
  qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
    (drule_then strip_assume_tac) >> decide_tac
QED

Triviality inl_fit_dyn_advance:
  inl_dynamic_geometry fl dyn s t /\ fl <= w2n s.vs_fmp /\ fl <= w2n t.vs_fmp /\
  w2n s'.vs_fmp = w2n s.vs_fmp + z /\ w2n t'.vs_fmp = w2n t.vs_fmp + z ==>
  dyn SUBMAP (if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n t.vs_fmp)) /\ inl_dynamic_geometry
    fl (if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n t.vs_fmp)) s' t'
Proof
  strip_tac >> Cases_on `z = 0`
  >- (simp[LET_THM] >> fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  simp[LET_THM] >>
  `FLOOKUP dyn (w2n s.vs_fmp,z) = NONE` by metis_tac[inl_fit_dyn_fresh] >>
  conj_tac >- (simp[SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >> fs[FLOOKUP_DEF]) >>
  qpat_x_assum `inl_dynamic_geometry _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_dynamic_geometry_def]) >>
  PURE_REWRITE_TAC [inl_dynamic_geometry_def] >> conj_tac
  >- (rpt gen_tac >> simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> strip_tac >> fs[] >>
      qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
        (drule_then strip_assume_tac) >> decide_tac) >>
  rpt gen_tac >> simp[FLOOKUP_UPDATE] >>
  IF_CASES_TAC >> IF_CASES_TAC >> strip_tac >> fs[] >>
  TRY (qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
        (drule_then strip_assume_tac) >> decide_tac >> NO_TAC) >>
  metis_tac[]
QED

Triviality inl_fit_param_advance:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  inl_param_values sites dyn HP PG src dst /\ src' = src /\ dst' = dst ==>
  inl_param_values sites' dyn' HP PG src' dst'
Proof
  metis_tac[inl_fit_param_maps]
QED

Triviality inl_fit_alloca_result_fields:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [v] /\
  step_inst_base i s = OK sp ==>
  ?b z. FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  sp.vs_vars = s.vs_vars |+ (v,n2w b) /\ sp.vs_fmp = s.vs_fmp /\
  sp.vs_allocas = s.vs_allocas |+ (i.inst_id,(b,z)) /\
  (case FLOOKUP s.vs_allocas i.inst_id of
    NONE => b = s.vs_alloca_next /\ z = w2n sz /\ sp.vs_alloca_next = b+z
  | SOME p => p = (b,z) /\ sp.vs_alloca_next = s.vs_alloca_next)
Proof
  strip_tac >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_alloca_def, eval_operand_def] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> simp[] >>
  TRY (PairCases_on `x`) >>
  simp[update_var_def, FLOOKUP_UPDATE] >> strip_tac >> gvs[] >>
  fs[FLOOKUP_DEF, FUPDATE_ELIM]
QED

Triviality inl_fit_dalloca_result_fields:
  i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ i.inst_outputs = [v] /\
  eval_operand op s = SOME sz /\ step_inst_base i s = OK sp ==>
  sp.vs_vars = s.vs_vars |+ (v,s.vs_fmp) /\ sp.vs_allocas = s.vs_allocas /\
  sp.vs_fmp = s.vs_fmp + n2w (venomLayout$ceil32 (w2n sz))
Proof
  strip_tac >> qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, update_var_def] >> strip_tac >> gvs[] >> REFL_TAC
QED

Triviality inl_fit_dalloca_replay:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_dynamic_geometry fl dyn f.if_state t /\ fl <= w2n f.if_state.vs_fmp /\
  i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ i.inst_outputs = [v] /\
  j.inst_opcode = DALLOCA /\ j.inst_operands = [rop] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand op f.if_state = SOME sz /\ eval_operand rop t = SOME sz /\
  dalloca_no_wrap j t /\ step_inst_base i f.if_state = OK sp /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) ==>
  ?tp dyn'.
    step_inst_base j t = OK tp /\
    dyn SUBMAP dyn' /\ inl_dynamic_geometry fl dyn' sp tp /\
    inl_R lo D (step_taint i f.if_state sp tn) sites dyn' ids
      ((f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
                 if_prov := step_prov PG f.if_prov i sp;
                 if_tvar := (step_taint i f.if_state sp tn).t_var|>)::fs) tp /\
    sp.vs_vars = f.if_state.vs_vars |+ (v,f.if_state.vs_fmp) /\
    tp.vs_vars = t.vs_vars |+ (f.if_var v,t.vs_fmp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `w2n f.if_state.vs_fmp <= w2n t.vs_fmp` by fs[inl_R_def, LET_THM] >>
  `fl <= w2n t.vs_fmp` by decide_tac >>
  `(venomLayout$ceil32 (w2n sz) <> 0 ==> FLOOKUP dyn
    (w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE)` by
    metis_tac[inl_fit_dyn_fresh] >>
  drule_all inl_dalloca_relation_step >> simp[LET_THM] >>
  disch_then (qspecl_then [`PG`,`HP`] strip_assume_tac) >>
  qexistsl_tac [`t'`,`if venomLayout$ceil32 (w2n sz) = 0 then dyn
      else dyn |+ ((w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n t.vs_fmp)`] >>
  asm_rewrite_tac[] >>
  `w2n sp.vs_fmp = w2n f.if_state.vs_fmp + venomLayout$ceil32 (w2n sz) /\
   w2n t'.vs_fmp = w2n t.vs_fmp + venomLayout$ceil32 (w2n sz)` by
    (mp_tac (Q.INST [`s` |-> `f.if_state`,`inst` |-> `i`, `target` |-> `j`,
      `w` |-> `f.if_var v`] (SPEC_ALL inl_dalloca_step)) >>
     asm_simp_tac (srw_ss()) [LET_THM] >> metis_tac[exec_result_11]) >>
  `sp.vs_vars = f.if_state.vs_vars |+ (v,f.if_state.vs_fmp)` by
    metis_tac[inl_fit_dalloca_result_fields] >>
  `t'.vs_vars = t.vs_vars |+ (f.if_var v,t.vs_fmp)` by
    metis_tac[inl_fit_dalloca_result_fields] >>
  asm_rewrite_tac[] >>
  drule_all inl_fit_dyn_advance >> simp[LET_THM]
QED

(* Reassemble an ordinary next edge using the same occurrence owner and the
   exact witness updates of the source constructor. *)
Triviality inl_fit_allocation_reclose:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ inliner_allocation_fits vs C i s /\
  (i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.vs_fmp) /\
  active_inst fn i s /\ step_inst fuel C i s = OK sp /\
  active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ (fs = [] ==> a.ia_inst = i) /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
  sp.vs_vars = s.vs_vars |+ (v,x) /\ tp.vs_vars = a.ia_state.vs_vars |+ (f.if_var v,y) /\
  inl_R lo D (step_taint i s sp tn) sites' dyn' (inl_site_clone_ids site)
    ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
       if_prov := step_prov PG G i sp; if_tvar := (step_taint i s sp tn).t_var|>)::fs) tp ==>
  ?f' na. na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state.vs_params = a.ia_state.vs_params /\
    inl_fit_at vs C C' lo D site
      (JointConfig stk PG (step_prov PG G i sp) (step_taint i s sp tn) fn ni
        (sp with vs_inst_idx := SUC s.vs_inst_idx) oms (origin_step PG om i sp) hs
        (h ++ [OriginOrdinary fuel sp; OriginObserve
          (OriginSnapshot fn PG (step_prov PG G i sp) (origin_step PG om i sp) ni
             (sp with vs_inst_idx := SUC s.vs_inst_idx))]))
      n owner U (occurrence_sites_step owner B i sp) HP
      (occurrence_step owner HP H i sp) f' fs na suspended sites' dyn'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
   i.inst_opcode <> ADD /\ i.inst_opcode <> SUB` by fs[is_terminator_def] >>
  `?na. inl_at_activation vs C' na /\
    inl_site_frame_position site (f with if_state := sp with vs_inst_idx := SUC s.vs_inst_idx) fs na /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry` by
    (qpat_assum `f.if_state = s` (SUBST1_TAC o SYM) >>
     irule inl_fit_value_next_position >> simp[] >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`C`,`fuel`,`i`,`id`,`ist`,`ist'`] >> fs[]) >>
  qabbrev_tac `f' = f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
       if_occ := occurrence_step owner HP H i sp; if_prov := step_prov PG G i sp;
       if_tvar := (step_taint i s sp tn).t_var|>` >>
  `a.ia_inst.inst_opcode <> INVOKE /\ ~is_terminator a.ia_inst.inst_opcode` by metis_tac[] >>
  `sp.vs_params = s.vs_params /\ tp.vs_params = a.ia_state.vs_params /\
   sp.vs_labels = s.vs_labels /\ tp.vs_labels = a.ia_state.vs_labels` by
    (imp_res_tac step_inst_non_invoke >> imp_res_tac step_inst_base_preserves_all >> fs[]) >>
  qexistsl_tac [`f'`,`na`] >>
  simp[inl_fit_at_def] >>
  conj_tac >- metis_tac[guarded_frame_reachable_next] >>
  reverse conj_tac
  >- (irule occurrence_annotation_next >> simp[] >> metis_tac[]) >>
  PURE_REWRITE_TAC [inl_site_boundary_def] >>
  suspend "post"
QED

Resume inl_fit_allocation_reclose[post]:
  `EVERY (\g. inl_available g.if_var g.if_state na.ia_state) (f'::fs)` by
    (simp[EVERY_DEF] >> conj_tac
     >- (simp[Abbr `f'`] >> irule inl_fit_available_extend >>
         qexistsl_tac [`[v]`,`s`,`a.ia_state`] >>
         gvs[EVERY_DEF, SUBSET_DEF, DISJ_COMM]) >>
     simp[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM g fs` >>
     irule inl_fit_available_extend >>
     qexistsl_tac [`[]`,`g.if_state`,`a.ia_state`] >>
     fs[EVERY_MEM, SUBSET_DEF]) >>
  simp[Abbr`f'`] >> rpt conj_tac
  >- metis_tac[occ_frame_reachable_next]
  >- (qpat_assum `inl_site_frame_position site (f with if_state := _) fs na` mp_tac >>
      Cases_on `fs` >> fs[inl_site_frame_position_def])
  >- (qpat_assum `inl_R _ _ _ _ _ _ (_::fs) tp`
        (qspecl_then [`SUC s.vs_inst_idx`,`SUC a.ia_state.vs_inst_idx`] mp_tac o
           MATCH_MP inl_fit_idx_relation) >> simp[])
  >- metis_tac[inl_fit_param_advance]
  >- (qpat_x_assum `inl_dynamic_geometry _ dyn' sp tp` mp_tac >>
      simp[inl_dynamic_geometry_def] >> metis_tac[])
  >> (Cases_on `fs` >> fs[]
      >> (rename1 `case rest of [] => _ | _::_ => _` ORELSE
          (metis_tac[inl_fit_saved_advance] >> NO_TAC))
      >> Cases_on `rest` >> fs[] >>
      metis_tac[inl_fit_saved_advance, inl_fit_param_maps])
QED

Finalise inl_fit_allocation_reclose[local]

Triviality inl_fit_retained_alloc_inst:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\
  wf_function f.if_fn /\ wf_function a.ia_fn /\
  active_inst f.if_fn i f.if_state /\ active_inst a.ia_fn a.ia_inst a.ia_state /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] ==> a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels f.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
    fs[wf_function_def] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[] >>
  qpat_x_assum `MEM i.inst_opcode _` kall_tac >>
  imp_res_tac active_inst_block_lookup >>
  gvs[inl_site_frame_position_def] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[] >- (
    `f.if_state.vs_current_bb = site.site_block.bb_label ==>
       f.if_state.vs_inst_idx <> site.site_index` by
       (qpat_assum `inl_site_layout C C' id ist ist' site` mp_tac >>
        PURE_REWRITE_TAC [inl_site_layout_def, LET_THM] >>
        strip_tac >> strip_tac >> strip_tac >> gvs[]) >>
    `i.inst_opcode <> PHI` by simp[] >>
    drule_all inl_site_layout_caller_inst >>
    fs[inl_caller_pc_def, LET_THM] >> strip_tac >> gvs[]) >>
  gvs[]
QED

Triviality inl_fit_boundary_alloc_inst:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  active_inst fn i s /\ wf_function fn /\ MEM i.inst_opcode [ALLOCA;DALLOCA] ==>
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_operands_mapped f.if_var i a.ia_inst /\
  (i.inst_opcode = ALLOCA ==> a.ia_inst.inst_id = f.if_alloca_id i.inst_id) /\
  (fs = [] ==> a.ia_inst = i)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
   ~is_param_opcode i.inst_opcode` by fs[is_param_opcode_def] >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  asm_rewrite_tac[] >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by metis_tac[raw_reachable_active] >>
  irule inl_fit_retained_alloc_inst >> asm_rewrite_tac[] >>
  qexistsl_tac [`C`,`C'`,`f`,`id`,`ist`,`ist'`,`site`] >> fs[]
QED

Triviality inl_fit_boundary_source_raw:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  EVERY wf_function C.ctx_functions ==> raw_reachable vs C fn i s
Proof
  strip_tac >> qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> simp[]
QED

Triviality inl_fit_dalloca_success_shape:
  i.inst_opcode = DALLOCA /\ step_inst_base i s = OK sp ==>
  ?op v sz. i.inst_operands = [op] /\ i.inst_outputs = [v] /\
      eval_operand op s = SOME sz
Proof
  strip_tac >> qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_fit_dalloca_live_next:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inliner_allocation_fits vs C i s /\ inlined_dallocas_fit vs C' /\
  i.inst_opcode = DALLOCA /\
  (!op sz. i.inst_operands = [op] /\ eval_operand op s = SOME sz ==>
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' ==>
  ?sites' dyn' f' na.
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state.vs_params = a.ia_state.vs_params /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
    inl_fit_at vs C C' lo D site q' n owner U (occurrence_sites_step owner B i sp)
      HP (occurrence_step owner HP H i sp) f' fs na suspended sites' dyn'
Proof
  simp_tac (srw_ss()) [joint_transition_ordinary] >>
  disch_then (strip_assume_tac) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist /\
   w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    (qpat_assum `inliner_guarded_site_inv _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [inliner_guarded_site_inv_def] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY` by
    fs[inliner_shape_ok_def, LET_THM, o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all inl_fit_boundary_source_raw >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  drule raw_reachable_initial_fmp >> strip_tac >>
  `wf_function fn` by metis_tac[EVERY_MEM] >>
  `ctx_has_dalloca C` by (simp[ctx_has_dalloca_def,EXISTS_MEM] >> metis_tac[]) >>
  `dyn_floor C vs <= w2n s.vs_fmp` by fs[dyn_floor_def] >>
  `MEM i.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  drule_all inl_fit_boundary_alloc_inst >> strip_tac >>
  drule_all inl_fit_distinct_local_names >> strip_tac >>
  `a.ia_inst.inst_opcode = DALLOCA` by metis_tac[] >>
  `dalloca_no_wrap a.ia_inst a.ia_state` by metis_tac[inlined_dallocas_fit_def] >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  drule_all inl_fit_dalloca_success_shape >> strip_tac >>
  `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz /\
   a.ia_inst.inst_operands = [inl_map_operand f.if_var op]` by metis_tac[] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `(!u. f.if_var u = f.if_var v ==> u = v) /\
   a.ia_inst.inst_outputs = [f.if_var v]` by fs[INJ_DEF] >>
  `!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by
    metis_tac[] >>
  `?tp dyn'. step_inst_base a.ia_inst a.ia_state = OK tp /\
    dyn SUBMAP dyn' /\ inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
    inl_R lo D (step_taint i s sp tn) sites dyn' (inl_site_clone_ids site)
      ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
                 if_prov := step_prov PG G i sp;
                 if_tvar := (step_taint i s sp tn).t_var|>)::fs) tp /\
    sp.vs_vars = s.vs_vars |+ (v,s.vs_fmp) /\
    tp.vs_vars = a.ia_state.vs_vars |+ (f.if_var v,a.ia_state.vs_fmp)` by
    (map_every (fn q => qpat_assum q (SUBST_ALL_TAC o SYM))
       [`f.if_state = s`,`f.if_owner = owner`,`f.if_occ = H`,`f.if_prov = G`] >>
     drule_all inl_fit_dalloca_replay >>
     disch_then (qspecl_then [`PG`,`HP`] ACCEPT_TAC)) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by
    (irule EQ_TRANS >> qexists_tac `step_inst_base a.ia_inst a.ia_state` >>
     simp[step_inst_non_invoke]) >>
  `ld_joint_erasure sites (occurrence_sites_step owner B i sp)` by
    asm_simp_tac (srw_ss()) [occurrence_sites_step_def] >>
  qexistsl_tac [`sites`,`dyn'`] >> asm_rewrite_tac[SUBMAP_REFL] >>
  irule inl_fit_allocation_reclose >> asm_rewrite_tac[SUBMAP_REFL] >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`dyn`,`f`,`sites`,`0`,`tp`,`v`,`s.vs_fmp`,`a.ia_state.vs_fmp`] >>
  asm_simp_tac (srw_ss()) [SUBMAP_REFL]
QED

Triviality inl_fit_alloca_success_shape:
  i.inst_opcode = ALLOCA /\ step_inst_base i s = OK sp ==>
  ?v sz. i.inst_operands = [Lit sz] /\ i.inst_outputs = [v]
Proof
  strip_tac >> drule_all alloca_success_literal >> strip_tac >>
  qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_alloca_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_fit_alloca_annotations:
  i.inst_opcode = ALLOCA /\ i.inst_outputs = [v] /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) ==>
  occurrence_step owner HP H i sp = H |+ (v,(owner,i.inst_id)) /\
  step_prov PG G i sp = G |+ (v,(b,z))
Proof
  simp[occurrence_step_def,occurrence_out_def,step_prov_def,out_prov_def,set_prov_def]
QED

Triviality inl_fit_alloca_replay:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [v] /\
  j.inst_opcode = ALLOCA /\ j.inst_operands = [Lit sz] /\ j.inst_outputs = [f.if_var v] /\
  j.inst_id = f.if_alloca_id i.inst_id /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (FLOOKUP f.if_state.vs_allocas i.inst_id = NONE ==>
    FLOOKUP sites (f.if_owner,i.inst_id) = NONE /\
    j.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP t.vs_allocas j.inst_id = SOME (c,z) ==> z = w2n sz)) /\
  step_inst_base i f.if_state = OK sp ==>
  ?tp b c z.
    step_inst_base j t = OK tp /\
    FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
    FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) /\
    inl_R lo D (step_taint i f.if_state sp tn)
      (sites |+ ((f.if_owner,i.inst_id),(b,c,z))) dyn ids
      ((f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
                 if_prov := step_prov PG f.if_prov i sp;
                 if_tvar := (step_taint i f.if_state sp tn).t_var|>)::fs) tp /\
    sp.vs_vars = f.if_state.vs_vars |+ (v,n2w b) /\
    tp.vs_vars = t.vs_vars |+ (f.if_var v,n2w c) /\
    sp.vs_fmp = f.if_state.vs_fmp /\ tp.vs_fmp = t.vs_fmp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_alloca_step >> simp[LET_THM] >> strip_tac >>
  drule_all inl_fit_alloca_annotations >> strip_tac >>
  qexistsl_tac [`t'`,`b`,`c`,`z`] >> simp[] >>
  metis_tac[inl_fit_alloca_result_fields,optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED

Triviality inl_fit_alloca_site_fresh:
  ld_joint_erasure sites B /\ occurrence_allocas_ok B owner s /\
  FLOOKUP s.vs_allocas aid = NONE ==> FLOOKUP sites (owner,aid) = NONE
Proof
  simp[occurrence_allocas_ok_def] >> strip_tac >>
  Cases_on `FLOOKUP sites (owner,aid)` >> simp[] >>
  PairCases_on `x` >> fs[ld_joint_erasure_def] >> metis_tac[optionTheory.NOT_SOME_NONE]
QED

Triviality inl_fit_alloca_site_erasure:
  ld_joint_erasure sites B /\ i.inst_opcode = ALLOCA /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) ==>
  ld_joint_erasure (sites |+ ((owner,i.inst_id),(b,c,z)))
    (occurrence_sites_step owner B i sp)
Proof
  simp[occurrence_sites_step_def,ld_joint_erasure_def,FDOM_FUPDATE,FLOOKUP_UPDATE] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Triviality inl_fit_alloca_hit_sites:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  f.if_state = s /\ f.if_owner = owner /\ j.inst_id = f.if_alloca_id i.inst_id /\
  i.inst_opcode = ALLOCA /\ j.inst_opcode = ALLOCA /\
  i.inst_operands = [Lit sz] /\ j.inst_operands = [Lit sz] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) /\
  FLOOKUP s.vs_allocas i.inst_id <> NONE ==>
  FLOOKUP sites (owner,i.inst_id) = SOME (b,c,z)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?p. FLOOKUP s.vs_allocas i.inst_id = SOME p` by metis_tac[optionTheory.option_nchotomy] >>
  `p = (b,z)` by
    (qpat_x_assum `step_inst_base j t = OK tp` kall_tac >>
     drule_all inl_fit_alloca_result_fields >> simp[] >> metis_tac[]) >>
  `?d. FLOOKUP sites (owner,i.inst_id) = SOME (b,d,z) /\
       FLOOKUP t.vs_allocas j.inst_id = SOME(d,z)` by
    (qhdtm_x_assum `inl_R` mp_tac >> simp[inl_R_def, LET_THM] >> metis_tac[]) >>
  `d = c` by
    (qpat_x_assum `step_inst_base i s = OK sp` kall_tac >>
     drule_all inl_fit_alloca_result_fields >> simp[] >> metis_tac[]) >> simp[]
QED

Triviality inl_fit_alloca_result_range:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [v] /\
  step_inst_base i s = OK sp /\ FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) ==>
  (case FLOOKUP s.vs_allocas i.inst_id of
    NONE => b = s.vs_alloca_next /\ z = alloca_size i
  | SOME p => p = (b,z))
Proof
  strip_tac >> drule_all inl_fit_alloca_result_fields >> strip_tac >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id` >>
  gvs[vyperCompilerTheory.alloca_size_def]
QED

Triviality inl_fit_alloca_live_next:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inliner_allocation_fits vs C i s /\ i.inst_opcode = ALLOCA /\
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
      z = alloca_size i)) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' ==>
  ?sites' dyn' f' na.
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state.vs_params = a.ia_state.vs_params /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
    inl_fit_at vs C C' lo D site q' n owner U (occurrence_sites_step owner B i sp)
      HP (occurrence_step owner HP H i sp) f' fs na suspended sites' dyn'
Proof
  simp_tac (srw_ss()) [joint_transition_ordinary] >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  drule_all inl_fit_boundary_source_raw >> strip_tac >>
  `wf_function fn` by metis_tac[raw_reachable_members,EVERY_MEM] >>
  `MEM i.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  drule_all inl_fit_boundary_alloc_inst >> strip_tac >>
  drule_all inl_fit_distinct_local_names >> strip_tac >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  drule_all inl_fit_alloca_success_shape >> strip_tac >>
  qpat_x_assum `MEM i.inst_opcode _` kall_tac >>
  `a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
   a.ia_inst.inst_id = f.if_alloca_id i.inst_id /\
   a.ia_inst.inst_outputs = [f.if_var v]` by
     fs[inl_operands_mapped_def, inl_map_operand_def] >>
  `(!u. f.if_var u = f.if_var v ==> u = v) /\
   (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)` by
    metis_tac[INJ_DEF,IN_UNIV] >>
  qhdtm_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `occurrence_allocas_ok B owner s` by fs[occurrence_annotation_ok_def] >>
  `(FLOOKUP f.if_state.vs_allocas i.inst_id = NONE ==>
     FLOOKUP sites (f.if_owner,i.inst_id) = NONE /\
     a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
     (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==> z = w2n sz))` by
    (`alloca_size i = w2n sz` by
       (qpat_assum `i.inst_operands = [Lit sz]` (fn th =>
          simp_tac (srw_ss()) [vyperCompilerTheory.alloca_size_def, th])) >>
     strip_tac >> conj_tac >- metis_tac[inl_fit_alloca_site_fresh] >>
     metis_tac[]) >>
  `?tp b c z.
    step_inst_base a.ia_inst a.ia_state = OK tp /\
    FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
    FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
    inl_R lo D (step_taint i s sp tn) (sites |+ ((owner,i.inst_id),(b,c,z)))
      dyn (inl_site_clone_ids site)
      ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
                 if_prov := step_prov PG G i sp;
                 if_tvar := (step_taint i s sp tn).t_var|>)::fs) tp /\
    sp.vs_vars = s.vs_vars |+ (v,n2w b) /\
    tp.vs_vars = a.ia_state.vs_vars |+ (f.if_var v,n2w c) /\
    sp.vs_fmp = s.vs_fmp /\ tp.vs_fmp = a.ia_state.vs_fmp` by
    (map_every (fn q => qpat_assum q (SUBST_ALL_TAC o SYM))
       [`f.if_state = s`,`f.if_owner = owner`,`f.if_occ = H`,`f.if_prov = G`] >>
     drule_all inl_fit_alloca_replay >>
     disch_then (qspecl_then [`PG`,`HP`] ACCEPT_TAC)) >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by
    (irule EQ_TRANS >> qexists_tac `step_inst_base a.ia_inst a.ia_state` >>
     simp[step_inst_non_invoke]) >>
  qabbrev_tac `new_sites = sites |+ ((owner,i.inst_id),(b,c,z))` >>
  `sites SUBMAP new_sites /\
   ld_joint_geometry new_sites (FEMPTY : (num # num) |-> (num # num)) lo
     (owner::MAP (\u. u.of_owner) U) /\
   (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo new_sites
     (FEMPTY : (num # num) |-> (num # num)))` by
    (Cases_on `FLOOKUP s.vs_allocas i.inst_id = NONE`
     >- (`FLOOKUP sites (owner,i.inst_id) = NONE` by metis_tac[inl_fit_alloca_site_fresh] >>
         `b = s.vs_alloca_next /\ z = alloca_size i` by
           (qpat_x_assum `step_inst_base a.ia_inst _ = _` kall_tac >>
            drule_all inl_fit_alloca_result_range >>
            qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE`
              (fn th => simp_tac (srw_ss()) [th])) >>
         `b+z < dimword (:256) /\ (ctx_has_dalloca C ==> b+z <= w2n vs.vs_initial_fmp)` by
           (qpat_x_assum `inliner_allocation_fits _ _ _ _` mp_tac >>
            PURE_REWRITE_TAC [inliner_allocation_fits_def] >> metis_tac[]) >>
         `(case FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id of
            NONE => c = a.ia_state.vs_alloca_next /\ z = alloca_size a.ia_inst
          | SOME p => p = (c,z))` by
           (qpat_x_assum `step_inst_base i s = OK sp` kall_tac >>
            drule_all inl_fit_alloca_result_range >> disch_then ACCEPT_TAC) >>
         `a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs)` by metis_tac[] >>
         drule_all inl_fit_alloca_fresh_geometry >> strip_tac >>
         unabbrev_all_tac >> asm_rewrite_tac[SUBMAP_FUPDATE_FLOOKUP]) >>
     drule_all inl_fit_alloca_hit_sites >> strip_tac >>
     `new_sites = sites` by fs[Abbr `new_sites`,FLOOKUP_DEF,FUPDATE_ELIM] >>
     asm_simp_tac (srw_ss()) []) >>
  `ld_joint_erasure new_sites (occurrence_sites_step owner B i sp)` by
    (unabbrev_all_tac >> irule inl_fit_alloca_site_erasure >> asm_rewrite_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp tp` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     asm_rewrite_tac[inl_dynamic_geometry_def]) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  qexistsl_tac [`new_sites`,`dyn`] >> asm_rewrite_tac[SUBMAP_REFL] >>
  irule inl_fit_allocation_reclose >> asm_rewrite_tac[SUBMAP_REFL] >>
  qpat_assum `i.inst_opcode = ALLOCA` (fn th => simp_tac (srw_ss()) [th]) >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`dyn`,`f`,`sites`,`0`,`tp`,`v`,`n2w b`,`n2w c`] >>
  asm_simp_tac (srw_ss()) [SUBMAP_REFL]
QED

(* The certificates are consumed at the exact live occurrence, before the
   source and target allocation steps advance their respective activations. *)
Theorem inl_fit_alloc_next_at:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ inliner_allocation_fits vs C i s /\
  (i.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
       z = alloca_size i)) /\
  (!op sz. i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\
    eval_operand op s = SOME sz ==>
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' ==>
  ?sites' dyn' f' na.
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state.vs_params = a.ia_state.vs_params /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
    inl_fit_at vs C C' lo D site q' n owner U (occurrence_sites_step owner B i sp)
      HP (occurrence_step owner HP H i sp) f' fs na suspended sites' dyn'
Proof
  pure_rewrite_tac[inl_fit_at_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = ALLOCA`
  >- (`inliner_shape_ok C /\ inliner_site_fresh C ist` by
        (qpat_assum `inliner_guarded_site_inv _ _ _ _` mp_tac >>
         PURE_REWRITE_TAC [inliner_guarded_site_inv_def] >> metis_tac[]) >>
      `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
        (qpat_assum `o1_run_state_ok _` mp_tac >>
         simp_tac (srw_ss()) [o1_run_state_ok_def,o1_initial_state_ok_def]) >>
      `lo <= vs.vs_alloca_next` by
        (qpat_assum `inliner_guarded_access _ _ _` mp_tac >>
         PURE_REWRITE_TAC [inliner_guarded_access_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
      `FLOOKUP s.vs_allocas i.inst_id = NONE ==>
        a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
        (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
          z = alloca_size i)` by metis_tac[] >>
      drule_all inl_fit_alloca_live_next >> simp[]) >>
  `i.inst_opcode = DALLOCA` by fs[] >>
  `!op sz. i.inst_operands = [op] /\ eval_operand op s = SOME sz ==>
     a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz` by metis_tac[] >>
  drule_all inl_fit_dalloca_live_next >> simp[]
QED

Theorem inl_fit_live_alloc_next:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_fit_live vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ inliner_allocation_fits vs C i s /\
  (!n owner U B HP H f fs a suspended sites dyn.
    inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    i.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
       z = alloca_size i)) /\
  (!n owner U B HP H f fs a suspended sites dyn op sz.
    inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ eval_operand op s = SOME sz ==>
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' ==>
  inl_fit_live vs C C' lo D site q'
Proof
  pure_rewrite_tac[inl_fit_live_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?n owner U B HP H f fs a suspended sites dyn. _` strip_assume_tac >>
  `inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
     n owner U B HP H f fs a suspended sites dyn` by simp[inl_fit_at_def] >>
  `i.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
       z = alloca_size i)` by metis_tac[] >>
  `!op sz. i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\
    eval_operand op s = SOME sz ==>
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz` by metis_tac[] >>
  drule_all inl_fit_alloc_next_at >> strip_tac >>
  Cases_on `q'` >>
  qpat_x_assum `inl_fit_at vs C C' lo D site _ n owner U _ HP _ _ fs _ suspended sites' dyn'`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
  pure_rewrite_tac[inl_fit_live_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`n`,`owner`,`U`,`occurrence_sites_step owner B i sp`,`HP`,
    `occurrence_step owner HP H i sp`,`f'`,`fs`,`na`,`suspended`,`sites'`,`dyn'`] >>
  asm_rewrite_tac[]
QED
