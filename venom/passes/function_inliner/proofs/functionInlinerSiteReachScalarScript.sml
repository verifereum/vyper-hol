Theory functionInlinerSiteReachScalar
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep
  fnFrameRequestPrefix venomInstProofs venomInstProofs1 venomExecProofs
  ptrTaintClean frameRelocationMemory rich_list string
  ptrDiscipline finite_map pred_set list arithmetic venomInst venomState
  o1LowerDloadOccurrence functionInlinerSiteRel venomExecSemantics
  functionInlinerSiteRun functionInlinerSiteGuard frameExecutionPrefix
  frameJointTransition unitTransformDefs functionInlinerSiteScalarStep
  functionInlinerSiteReplayAdvance runtimeProvenanceSources
  functionInlinerSiteReachOrdinaryPost

(* Writes change the ghost bridge only at the corresponding output. *)
Theorem scalar_ghost_write[local]:
  inl_reach_frame_ghost sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  (i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]) /\
  inl_effect_outputs f fs i j /\
  FDOM sp.vs_vars SUBSET FDOM f.if_state.vs_vars UNION set i.inst_outputs /\
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP f.if_occ i sp)
    (out_prov PG f.if_prov i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i f.if_state ==>
  inl_reach_frame_ghost sites dyn
    (f with <| if_state := sp with vs_inst_idx := k;
               if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
               if_prov := step_prov PG f.if_prov i sp;
               if_tvar := (step_taint i f.if_state sp tn).t_var |>)
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp[inl_reach_frame_ghost_def, occurrence_step_def, step_prov_def,
       step_taint_def, op_taint_def] >>
  qx_gen_tac `u` >> strip_tac >> Cases_on `MEM u i.inst_outputs`
  >- (`i.inst_outputs = [u] /\ j.inst_outputs = [f.if_var u]` by
       (fs[inl_effect_outputs_def] >> metis_tac[MEM]) >>
      Cases_on `occurrence_out f.if_owner HP f.if_occ i sp` >>
      Cases_on `out_prov PG f.if_prov i sp` >> Cases_on `out_prov tPG tG j tp` >>
      gvs[set_prov_def, set_var_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  `~MEM (f.if_var u) j.inst_outputs` by
    (gvs[inl_effect_outputs_def, INJ_DEF, MEM_MAP, MEM] >> metis_tac[]) >>
  `u IN FDOM f.if_state.vs_vars` by
    (qpat_x_assum `_ SUBSET _ UNION _`
       (qspec_then `u` mp_tac o REWRITE_RULE[SUBSET_DEF, IN_UNION]) >> simp[]) >>
  rw[set_prov_non_output, set_var_taint_lookup] >>
  fs[inl_reach_frame_ghost_def, op_taint_def]
QED

Theorem scalar_ghost_coframes[local]:
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j ==>
  EVERY (\g. inl_reach_frame_ghost sites dyn g
      (step_prov tPG tG j tp) (step_taint j t tp tt).t_var) fs
Proof
  simp[inl_effect_outputs_def, inl_reach_frame_ghost_def, EVERY_MEM,
       MEM_MAP, step_prov_def, step_taint_def, op_taint_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `~MEM (g.if_var v) (MAP f.if_var i.inst_outputs)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  simp[set_prov_non_output, set_var_taint_lookup]
QED

Definition inl_reach_scalar_advance_def:
  inl_reach_scalar_advance c i post =
    c with <|rc_inst := i;
             rc_state := post with vs_inst_idx := SUC c.rc_state.vs_inst_idx;
             rc_prov := step_prov c.rc_params c.rc_prov c.rc_inst post;
             rc_taint := step_taint c.rc_inst c.rc_state post c.rc_taint|>
End

Theorem scalar_advance_position[local]:
  inl_site_frame_position site f fs a /\
  sp.vs_current_bb = f.if_state.vs_current_bb /\
  tp.vs_current_bb = a.ia_state.vs_current_bb /\
  (fs = [] /\ f.if_fn = site.site_caller ==>
     ~(f.if_state.vs_current_bb = site.site_block.bb_label /\
       f.if_state.vs_inst_idx = site.site_index)) ==>
  inl_site_frame_position site
    (f with <|if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx;
              if_occ := H; if_prov := G; if_tvar := tv|>) fs
    (a with <|ia_state := tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx;
              ia_inst := j|>)
Proof
  Cases_on `fs` >> simp[inl_site_frame_position_def, inl_clone_pc_def] >>
  Cases_on `f.if_fn = site.site_caller` >> simp[] >> strip_tac >>
  drule inl_caller_pc_next >> impl_tac >- metis_tac[] >>
  simp[inl_caller_pc_def, next_inst_def, LET_THM, ADD1]
QED

Theorem scalar_advance_available[local]:
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  inl_effect_outputs f fs i j /\
  FDOM sp.vs_vars = FDOM f.if_state.vs_vars UNION set i.inst_outputs /\
  FDOM tp.vs_vars = FDOM t.vs_vars UNION set j.inst_outputs /\
  sp.vs_labels = t.vs_labels /\ tp.vs_labels = t.vs_labels ==>
  EVERY (\g. inl_available g.if_var g.if_state (tp with vs_inst_idx := tk))
    ((f with <|if_state := sp with vs_inst_idx := sk;
               if_occ := H; if_prov := G; if_tvar := tv|>)::fs)
Proof
  simp[inl_effect_outputs_def, EVERY_MEM, inl_available_def, lookup_var_def,
       FLOOKUP_DEF, MEM_MAP] >> metis_tac[]
QED

Theorem scalar_saved_and_params[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  a'.ia_fn = w.rw_activation.ia_fn /\ a'.ia_entry = w.rw_activation.ia_entry /\
  sp.vs_params = s.rc_state.vs_params /\ tp.vs_params = t.rc_state.vs_params ==>
  ((case w.rw_coframes of
      [] => inl_saved_activations vs C' lo D site w.rw_sites w.rw_dyn a'
               s.rc_stack w.rw_occ_stack w.rw_suspended
    | [g] => ?cf stk' ofr U'.
          s.rc_stack = cf::stk' /\ w.rw_occ_stack = ofr::U' /\
          inl_saved_frame g cf ofr /\
          inl_param_values w.rw_sites w.rw_dyn ofr.of_params cf.cf_params
             g.if_state.vs_params tp.vs_params /\
          inl_saved_activations vs C' lo D site w.rw_sites w.rw_dyn a'
              stk' U' w.rw_suspended
    | _ => F)) /\
  (w.rw_coframes = [] ==> inl_param_values w.rw_sites w.rw_dyn
      w.rw_occ_params s.rc_params sp.vs_params tp.vs_params)
Proof
  simp[inl_reach_aligned_def, inl_site_boundary_def] >>
  Cases_on `w.rw_coframes` >> simp[]
  >- (strip_tac >> conj_tac >- metis_tac[inl_saved_activations_advance, SUBMAP_REFL] >> fs[]) >>
  Cases_on `t'` >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[inl_saved_activations_advance, SUBMAP_REFL]
QED

Theorem scalar_advance_aligned:
  inl_reach_aligned vs C C' lo D site s t w /\
  step_inst 0 C s.rc_inst s.rc_state = OK sp /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  ~is_terminator s.rc_inst.inst_opcode /\ ~is_terminator t.rc_inst.inst_opcode /\
  s.rc_inst.inst_opcode <> INVOKE /\ t.rc_inst.inst_opcode <> INVOKE /\
  s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA /\
  inliner_allocation_fits vs C s.rc_inst s.rc_state /\
  (s.rc_inst.inst_opcode = ADD \/ s.rc_inst.inst_opcode = SUB ==>
    !a b. s.rc_inst.inst_operands = [a;b] ==>
           op_prov s.rc_prov a = NONE \/ op_prov s.rc_prov b = NONE) /\
  active_inst s.rc_fn si (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx) /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) /\
  (w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
       ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\
         s.rc_state.vs_inst_idx = site.site_index)) /\
  sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp /\
  (s.rc_inst.inst_outputs = [] \/ ?v. s.rc_inst.inst_outputs = [v]) /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
  FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs /\
  inl_reach_prov w.rw_sites w.rw_dyn
    (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
    (out_prov s.rc_params s.rc_prov s.rc_inst sp)
    (out_prov t.rc_params t.rc_prov t.rc_inst tp) /\
  out_taint t.rc_taint t.rc_inst t.rc_state SUBSET out_taint s.rc_taint s.rc_inst s.rc_state /\
  inl_reach_shared_taint (step_taint s.rc_inst s.rc_state sp s.rc_taint)
    (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
  inl_reach_mem_taint lo w.rw_sites w.rw_dyn (step_taint s.rc_inst s.rc_state sp s.rc_taint)
    (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
  inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp) ==>
  ?w'. inl_reach_aligned vs C C' lo D site
         (inl_reach_scalar_advance s si sp) (inl_reach_scalar_advance t ti tp) w'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `H = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `G = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `tn = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tns = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `f' = w.rw_frame with <|if_state := sn; if_occ := H; if_prov := G; if_tvar := tn.t_var|>` >>
  qabbrev_tac `a' = w.rw_activation with <|ia_state := tns; ia_inst := ti|>` >>
  qabbrev_tac `tG = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `tt = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  `a'.ia_fn = w.rw_activation.ia_fn /\ a'.ia_entry = w.rw_activation.ia_entry` by simp[Abbr`a'`] >>
  `step_inst_base s.rc_inst s.rc_state = OK sp /\ step_inst_base t.rc_inst t.rc_state = OK tp` by
    metis_tac[step_inst_non_invoke] >>
  `sp.vs_params = s.rc_state.vs_params /\ tp.vs_params = t.rc_state.vs_params /\
   sp.vs_labels = s.rc_state.vs_labels /\ tp.vs_labels = t.rc_state.vs_labels /\
   sp.vs_current_bb = s.rc_state.vs_current_bb /\ tp.vs_current_bb = t.rc_state.vs_current_bb` by
    metis_tac[step_inst_base_preserves_all] >>
  drule_all scalar_saved_and_params >> strip_tac >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                     inl_reach_guarded_def, inl_reach_active_def]) >>
  `occurrence_sites_step w.rw_owner w.rw_births s.rc_inst sp = w.rw_births` by
    simp[occurrence_sites_step_def] >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G tn s.rc_fn si sn` by
    (simp[Abbr`G`, Abbr`tn`, Abbr`sn`] >> irule guarded_frame_reachable_next >>
     simp[] >> qexists_tac `0` >> simp[]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G tn s.rc_fn si sn
     w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H` by
    (simp[Abbr`G`, Abbr`tn`, Abbr`sn`, Abbr`H`] >>
     PURE_ONCE_REWRITE_TAC[GSYM (ASSUME ``occurrence_sites_step w.rw_owner w.rw_births s.rc_inst sp = w.rw_births``)] >>
     irule occ_frame_reachable_next >> simp[] >>
     qexists_tac `0` >> simp[]) >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack w.rw_births
    w.rw_occ_params H s.rc_stack s.rc_params G sn` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`sp`, `s.rc_inst`, `SUC s.rc_state.vs_inst_idx`, `0`, `C`] mp_tac) >>
     simp[Abbr`G`, Abbr`H`, Abbr`sn`] >> metis_tac[]) >>
  `inl_at_activation vs C' a'` by
    (fs[inl_at_activation_def, Abbr`a'`, Abbr`tns`] >> metis_tac[execution_prefix_next]) >>
  `inl_site_frame_position site f' w.rw_coframes a'` by
    (simp_tac (srw_ss()) [Abbr`f'`, Abbr`a'`, Abbr`sn`, Abbr`tns`] >>
     qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_activation.ia_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule (SIMP_RULE (srw_ss()) [] scalar_advance_position) >> fs[]) >>
  `sp.vs_inst_idx = s.rc_state.vs_inst_idx /\ tp.vs_inst_idx = t.rc_state.vs_inst_idx` by
    metis_tac[step_inst_base_preserves_inst_idx] >>
  `inl_R lo D tn w.rw_sites w.rw_dyn (inl_site_clone_ids site) (f'::w.rw_coframes) tns` by
    (qpat_x_assum `inl_effect_result _ _ _ _ _ _ _ _ _ _ _ _ _`
       (assume_tac o SIMP_RULE (srw_ss()) [inl_effect_result_def, LET_THM]) >>
     drule inl_R_next_inst >> simp[Abbr`f'`, Abbr`sn`, Abbr`tns`, next_inst_def] >>
     simp[Abbr`G`, Abbr`H`, Abbr`tn`, ADD1, step_inst_base_preserves_inst_idx]) >>
  `EVERY (\g. inl_available g.if_var g.if_state tns) (f'::w.rw_coframes)` by
    (simp_tac (srw_ss()) [Abbr`f'`, Abbr`sn`, Abbr`tns`, Excl "EVERY_DEF"] >>
     irule scalar_advance_available >>
     qexistsl_tac [`s.rc_inst`, `t.rc_inst`, `t.rc_state`] >>
     fs[inl_available_def, EVERY_MEM] >> metis_tac[]) >>
  `inl_reach_frame_ghost w.rw_sites w.rw_dyn f' tG tt.t_var` by
    (simp_tac (srw_ss()) [Abbr`f'`, Abbr`sn`, Abbr`G`, Abbr`H`, Abbr`tn`, Abbr`tG`, Abbr`tt`] >>
     qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_owner = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_occ = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule (SIMP_RULE (srw_ss()) [] scalar_ghost_write) >>
     fs[EVERY_DEF, SUBSET_REFL] >> qexists_tac `w.rw_coframes` >> simp[]) >>
  `EVERY (\g. inl_reach_frame_ghost w.rw_sites w.rw_dyn g tG tt.t_var) w.rw_coframes` by
    (simp[Abbr`tG`, Abbr`tt`] >> irule scalar_ghost_coframes >> fs[EVERY_DEF] >>
     qexistsl_tac [`w.rw_frame`, `s.rc_inst`] >> simp[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn sn tns` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     simp[inl_dynamic_geometry_def, Abbr`sn`, Abbr`tns`] >> metis_tac[]) >>
  qexists_tac `w with <|rw_occ := H; rw_frame := f'; rw_activation := a'|>` >>
  unabbrev_all_tac >>
  fs[inl_reach_aligned_def, inl_reach_scalar_advance_def, inl_site_boundary_def,
     inl_reach_active_def, inl_reach_guarded_def] >>
  Cases_on `w.rw_coframes` >> fs[] >> Cases_on `t'` >> gvs[]
QED

Theorem scalar_aligned_operands[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  EVERY (\a. IS_SOME (eval_operand a s.rc_state)) s.rc_inst.inst_operands ==>
  !a. MEM a s.rc_inst.inst_operands ==>
    inl_reach_prov w.rw_sites w.rw_dyn
      (op_prov w.rw_frame.if_occ a) (op_prov w.rw_frame.if_prov a)
      (op_prov t.rc_prov (inl_map_operand w.rw_frame.if_var a)) /\
    op_taint t.rc_taint (inl_map_operand w.rw_frame.if_var a) SUBSET op_taint s.rc_taint a /\
    (op_prov w.rw_frame.if_prov a = NONE ==> op_prov w.rw_frame.if_occ a = NONE)
Proof
  strip_tac >> qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  rpt gen_tac >> disch_tac >>
  `IS_SOME (eval_operand a w.rw_frame.if_state)` by fs[EVERY_MEM] >>
  `inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame t.rc_prov t.rc_taint.t_var` by fs[] >>
  `inl_reach_prov w.rw_sites w.rw_dyn
     (op_prov w.rw_frame.if_occ a) (op_prov w.rw_frame.if_prov a)
     (op_prov t.rc_prov (inl_map_operand w.rw_frame.if_var a)) /\
   op_taint t.rc_taint (inl_map_operand w.rw_frame.if_var a) SUBSET op_taint s.rc_taint a` by
    (Cases_on `a` >> simp[inl_map_operand_def, op_prov_def, op_taint_def] >>
     TRY (simp[inl_reach_prov_def] >> NO_TAC) >>
     fs[inl_reach_frame_ghost_def, eval_operand_def, lookup_var_def,
        optionTheory.IS_SOME_EXISTS, flookup_thm] >>
     rename1 `MEM (Var v) _` >>
     qpat_assum `!v. v IN FDOM _ ==> _` (qspec_then `v` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `w.rw_frame.if_occ = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_tvar = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >> fs[op_taint_def]) >>
  simp[] >> fs[occurrence_annotation_ok_def] >>
  drule occurrence_op_erasure >> disch_then (qspec_then `a` mp_tac) >>
  simp[occurrence_param_ok_def] >> metis_tac[optionTheory.NOT_SOME_NONE]
QED

(* The shape and decoded inputs describe the current matched instructions,
   not a source or target postcondition. The only post selected by a caller
   is the one the target guarded constructor actually executed. *)
Theorem inl_reach_next_scalar:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_scalar_opcode s.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\ wf_function s.rc_fn /\
  (s.rc_inst.inst_opcode = PARAM ==> w.rw_coframes = []) /\
  (w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
     ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\
       s.rc_state.vs_inst_idx = site.site_index)) /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  inl_scalar_decoded w.rw_sites w.rw_dyn w.rw_frame w.rw_occ_params s.rc_params
    s.rc_taint s.rc_inst t.rc_inst t.rc_state /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  tp.vs_requests = t.rc_state.vs_requests /\
  ?sp si w'. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (inl_reach_scalar_advance s si sp) (inl_reach_scalar_advance t ti tp) w'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_scalar_opcode t.rc_inst.inst_opcode` by simp[] >>
  `step_inst_base t.rc_inst t.rc_state = OK tp` by metis_tac[inl_scalar_base] >>
  `tp.vs_requests = t.rc_state.vs_requests` by metis_tac[inl_scalar_fields] >> simp[] >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def, inl_reach_active_def]) >>
  `?sp. step_inst_base s.rc_inst s.rc_state = OK sp /\
        inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
           w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp)` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_step_pair >> simp[] >> qexistsl_tac [`t.rc_inst`, `t.rc_state`] >>
     qpat_assum `w.rw_activation.ia_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >> fs[]) >>
  `step_inst 0 C s.rc_inst s.rc_state = OK sp` by metis_tac[inl_scalar_base] >>
  `~is_terminator s.rc_inst.inst_opcode /\ ~is_terminator t.rc_inst.inst_opcode /\
   s.rc_inst.inst_opcode <> INVOKE /\ t.rc_inst.inst_opcode <> INVOKE /\
   s.rc_inst.inst_opcode <> PHI /\ t.rc_inst.inst_opcode <> PHI /\
   inliner_allocation_fits vs C s.rc_inst s.rc_state` by metis_tac[inl_scalar_base] >>
  drule_all active_inst_next_nonterminator >> strip_tac >>
  rename1 `active_inst s.rc_fn si (sp with vs_inst_idx := _)` >>
  qexistsl_tac [`sp`, `si`] >> simp[] >>
  `s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA` by
    (qpat_x_assum `inl_scalar_opcode s.rc_inst.inst_opcode` mp_tac >>
     simp[inl_scalar_opcode_def, frameRelocationScalarStepsTheory.scalar_binary_opcode_def,
          unitShapeDefsTheory.is_read0_opcode_def, MEM] >> strip_tac >> simp[]) >>
  `sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp` by
    metis_tac[inl_scalar_fields] >>
  `FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
   FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs` by
    (conj_tac >> irule step_inst_base_fdom >> simp[]) >>
  `EVERY (\a. IS_SOME (eval_operand a s.rc_state)) s.rc_inst.inst_operands` by
    fs[inl_scalar_decoded_def] >>
  drule scalar_aligned_operands >> simp[] >> strip_tac >>
  `(s.rc_inst.inst_opcode = ADD \/ s.rc_inst.inst_opcode = SUB) ==>
      !a b. s.rc_inst.inst_operands = [a;b] ==>
            op_prov s.rc_prov a = NONE \/ op_prov s.rc_prov b = NONE` by
    (disch_tac >> rpt gen_tac >> disch_tac >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_affine_one >> simp[] >>
     qpat_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `out_taint t.rc_taint t.rc_inst t.rc_state SUBSET out_taint s.rc_taint s.rc_inst s.rc_state` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_out_taint >> simp[] >>
     first_assum (irule_at Any) >> metis_tac[]) >>
  `inl_reach_prov w.rw_sites w.rw_dyn
     (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
     (out_prov s.rc_params s.rc_prov s.rc_inst sp) (out_prov t.rc_params t.rc_prov t.rc_inst tp)` by
    (qpat_assum `w.rw_frame.if_owner = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_occ = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_prov >> simp[] >>
     qpat_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _` (irule_at Any) >> simp[] >>
     disch_tac >> `w.rw_coframes = []` by simp[] >> fs[]) >>
  `inl_reach_shared_taint (step_taint s.rc_inst s.rc_state sp s.rc_taint)
     (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
   inl_reach_mem_taint lo w.rw_sites w.rw_dyn (step_taint s.rc_inst s.rc_state sp s.rc_taint)
     (step_taint t.rc_inst t.rc_state tp t.rc_taint)` by
    (imp_res_tac inl_scalar_taint_fields >>
     fs[inl_reach_shared_taint_def, inl_reach_mem_taint_def] >> metis_tac[]) >>
  `s.rc_inst.inst_outputs = [] \/ ?v. s.rc_inst.inst_outputs = [v]` by
    (irule inl_scalar_outputs >> simp[]) >>
  irule scalar_advance_aligned >> simp[] >> rpt conj_tac >>
  FIRST [qexists_tac `fuel` >> simp[] >> NO_TAC,
         qexists_tac `w` >> fs[] >> NO_TAC, metis_tac[]]
QED

(* The post package records the semantic facts for these particular cursor
   advances. Saved activations and their ledgers are packed separately. *)
Theorem scalar_advance_post:
  inl_reach_aligned vs C C' lo D site s t w /\
  step_inst 0 C s.rc_inst s.rc_state = OK sp /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  ~is_terminator s.rc_inst.inst_opcode /\ ~is_terminator t.rc_inst.inst_opcode /\
  s.rc_inst.inst_opcode <> INVOKE /\ t.rc_inst.inst_opcode <> INVOKE /\
  s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA /\
  inliner_allocation_fits vs C s.rc_inst s.rc_state /\
  (s.rc_inst.inst_opcode = ADD \/ s.rc_inst.inst_opcode = SUB ==>
    !a b. s.rc_inst.inst_operands = [a;b] ==>
           op_prov s.rc_prov a = NONE \/ op_prov s.rc_prov b = NONE) /\
  active_inst s.rc_fn si (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx) /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) /\
  (w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
       ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\
         s.rc_state.vs_inst_idx = site.site_index)) /\
  sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp /\
  (s.rc_inst.inst_outputs = [] \/ ?v. s.rc_inst.inst_outputs = [v]) /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
  FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs /\
  inl_reach_prov w.rw_sites w.rw_dyn
    (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
    (out_prov s.rc_params s.rc_prov s.rc_inst sp)
    (out_prov t.rc_params t.rc_prov t.rc_inst tp) /\
  out_taint t.rc_taint t.rc_inst t.rc_state SUBSET out_taint s.rc_taint s.rc_inst s.rc_state /\
  inl_reach_shared_taint (step_taint s.rc_inst s.rc_state sp s.rc_taint)
    (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
  inl_reach_mem_taint lo w.rw_sites w.rw_dyn (step_taint s.rc_inst s.rc_state sp s.rc_taint)
    (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
  inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp) ==>
  inl_reach_ordinary_post vs C C' lo D site s t w
    (inl_reach_scalar_advance s si sp) (inl_reach_scalar_advance t ti tp)
    (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp[inl_reach_ordinary_post_def, inl_reach_ordinary_witness_def,
       inl_reach_scalar_advance_def, inl_reach_guarded_def, inl_reach_active_def] >>
  qabbrev_tac `H = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `G = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `tn = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tns = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `f' = w.rw_frame with <|if_state := sn; if_occ := H; if_prov := G; if_tvar := tn.t_var|>` >>
  qabbrev_tac `a' = w.rw_activation with <|ia_state := tns; ia_inst := ti|>` >>
  qabbrev_tac `tG = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `tt = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  `step_inst_base s.rc_inst s.rc_state = OK sp /\ step_inst_base t.rc_inst t.rc_state = OK tp` by
    metis_tac[step_inst_non_invoke] >>
  `sp.vs_params = s.rc_state.vs_params /\ tp.vs_params = t.rc_state.vs_params /\
   sp.vs_labels = s.rc_state.vs_labels /\ tp.vs_labels = t.rc_state.vs_labels /\
   sp.vs_current_bb = s.rc_state.vs_current_bb /\ tp.vs_current_bb = t.rc_state.vs_current_bb` by
    metis_tac[step_inst_base_preserves_all] >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                     inl_reach_guarded_def, inl_reach_active_def]) >>
  `occurrence_sites_step w.rw_owner w.rw_births s.rc_inst sp = w.rw_births` by
    simp[occurrence_sites_step_def] >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G tn s.rc_fn si sn` by
    (simp[Abbr`G`, Abbr`tn`, Abbr`sn`] >> irule guarded_frame_reachable_next >>
     simp[] >> qexists_tac `0` >> simp[]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G tn s.rc_fn si sn
     w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H` by
    (simp[Abbr`G`, Abbr`tn`, Abbr`sn`, Abbr`H`] >>
     qpat_assum `occurrence_sites_step _ _ _ _ = _`
       (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule occ_frame_reachable_next >> simp[] >>
     qexists_tac `0` >> simp[]) >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack w.rw_births
    w.rw_occ_params H s.rc_stack s.rc_params G sn` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`sp`, `s.rc_inst`, `SUC s.rc_state.vs_inst_idx`, `0`, `C`] mp_tac) >>
     simp[Abbr`G`, Abbr`H`, Abbr`sn`] >> metis_tac[]) >>
  `inl_at_activation vs C' a'` by
    (fs[inl_at_activation_def, Abbr`a'`, Abbr`tns`] >> metis_tac[execution_prefix_next]) >>
  `inl_site_frame_position site f' w.rw_coframes a'` by
    (simp_tac (srw_ss()) [Abbr`f'`, Abbr`a'`, Abbr`sn`, Abbr`tns`] >>
     qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_activation.ia_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule (SIMP_RULE (srw_ss()) [] scalar_advance_position) >> fs[]) >>
  `sp.vs_inst_idx = s.rc_state.vs_inst_idx /\ tp.vs_inst_idx = t.rc_state.vs_inst_idx` by
    metis_tac[step_inst_base_preserves_inst_idx] >>
  `inl_R lo D tn w.rw_sites w.rw_dyn (inl_site_clone_ids site) (f'::w.rw_coframes) tns` by
    (qpat_x_assum `inl_effect_result _ _ _ _ _ _ _ _ _ _ _ _ _`
       (assume_tac o SIMP_RULE (srw_ss()) [inl_effect_result_def, LET_THM]) >>
     drule inl_R_next_inst >> simp[Abbr`f'`, Abbr`sn`, Abbr`tns`, next_inst_def] >>
     simp[Abbr`G`, Abbr`H`, Abbr`tn`, ADD1, step_inst_base_preserves_inst_idx]) >>
  `EVERY (\g. inl_available g.if_var g.if_state tns) (f'::w.rw_coframes)` by
    (simp_tac (srw_ss()) [Abbr`f'`, Abbr`sn`, Abbr`tns`, Excl "EVERY_DEF"] >>
     irule scalar_advance_available >>
     qexistsl_tac [`s.rc_inst`, `t.rc_inst`, `t.rc_state`] >>
     fs[inl_available_def, EVERY_MEM] >> metis_tac[]) >>
  `inl_reach_frame_ghost w.rw_sites w.rw_dyn f' tG tt.t_var` by
    (simp_tac (srw_ss()) [Abbr`f'`, Abbr`sn`, Abbr`G`, Abbr`H`, Abbr`tn`, Abbr`tG`, Abbr`tt`] >>
     qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_owner = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_occ = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule (SIMP_RULE (srw_ss()) [] scalar_ghost_write) >>
     fs[EVERY_DEF, SUBSET_REFL] >> qexists_tac `w.rw_coframes` >> simp[]) >>
  `EVERY (\g. inl_reach_frame_ghost w.rw_sites w.rw_dyn g tG tt.t_var) w.rw_coframes` by
    (simp[Abbr`tG`, Abbr`tt`] >> irule scalar_ghost_coframes >> fs[EVERY_DEF] >>
     qexistsl_tac [`w.rw_frame`, `s.rc_inst`] >> simp[]) >>
  unabbrev_all_tac >> fs[]
QED

Theorem inl_reach_next_scalar_post:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_scalar_opcode s.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\ wf_function s.rc_fn /\
  (s.rc_inst.inst_opcode = PARAM ==> w.rw_coframes = []) /\
  (w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
     ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\
       s.rc_state.vs_inst_idx = site.site_index)) /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  inl_scalar_decoded w.rw_sites w.rw_dyn w.rw_frame w.rw_occ_params s.rc_params
    s.rc_taint s.rc_inst t.rc_inst t.rc_state /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  tp.vs_requests = t.rc_state.vs_requests /\
  ?sp si. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    inl_reach_ordinary_post vs C C' lo D site s t w
      (inl_reach_scalar_advance s si sp) (inl_reach_scalar_advance t ti tp)
      (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_scalar_opcode t.rc_inst.inst_opcode` by simp[] >>
  `step_inst_base t.rc_inst t.rc_state = OK tp` by metis_tac[inl_scalar_base] >>
  `tp.vs_requests = t.rc_state.vs_requests` by metis_tac[inl_scalar_fields] >> simp[] >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def, inl_reach_active_def]) >>
  `?sp. step_inst_base s.rc_inst s.rc_state = OK sp /\
        inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
           w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp)` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_step_pair >> simp[] >> qexistsl_tac [`t.rc_inst`, `t.rc_state`] >>
     qpat_assum `w.rw_activation.ia_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >> fs[]) >>
  `step_inst 0 C s.rc_inst s.rc_state = OK sp` by metis_tac[inl_scalar_base] >>
  `~is_terminator s.rc_inst.inst_opcode /\ ~is_terminator t.rc_inst.inst_opcode /\
   s.rc_inst.inst_opcode <> INVOKE /\ t.rc_inst.inst_opcode <> INVOKE /\
   s.rc_inst.inst_opcode <> PHI /\ t.rc_inst.inst_opcode <> PHI /\
   inliner_allocation_fits vs C s.rc_inst s.rc_state` by metis_tac[inl_scalar_base] >>
  drule_all active_inst_next_nonterminator >> strip_tac >>
  rename1 `active_inst s.rc_fn si (sp with vs_inst_idx := _)` >>
  qexistsl_tac [`sp`, `si`] >> simp[] >>
  `s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA` by
    (qpat_x_assum `inl_scalar_opcode s.rc_inst.inst_opcode` mp_tac >>
     simp[inl_scalar_opcode_def, frameRelocationScalarStepsTheory.scalar_binary_opcode_def,
          unitShapeDefsTheory.is_read0_opcode_def, MEM] >> strip_tac >> simp[]) >>
  `sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp` by
    metis_tac[inl_scalar_fields] >>
  `FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
   FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs` by
    (conj_tac >> irule step_inst_base_fdom >> simp[]) >>
  `EVERY (\a. IS_SOME (eval_operand a s.rc_state)) s.rc_inst.inst_operands` by
    fs[inl_scalar_decoded_def] >>
  drule scalar_aligned_operands >> simp[] >> strip_tac >>
  `(s.rc_inst.inst_opcode = ADD \/ s.rc_inst.inst_opcode = SUB) ==>
      !a b. s.rc_inst.inst_operands = [a;b] ==>
            op_prov s.rc_prov a = NONE \/ op_prov s.rc_prov b = NONE` by
    (disch_tac >> rpt gen_tac >> disch_tac >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_affine_one >> simp[] >>
     qpat_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `out_taint t.rc_taint t.rc_inst t.rc_state SUBSET out_taint s.rc_taint s.rc_inst s.rc_state` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_out_taint >> simp[] >>
     first_assum (irule_at Any) >> metis_tac[]) >>
  `inl_reach_prov w.rw_sites w.rw_dyn
     (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
     (out_prov s.rc_params s.rc_prov s.rc_inst sp) (out_prov t.rc_params t.rc_prov t.rc_inst tp)` by
    (qpat_assum `w.rw_frame.if_owner = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_occ = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `w.rw_frame.if_prov = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     irule inl_scalar_prov >> simp[] >>
     qpat_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _` (irule_at Any) >> simp[] >>
     disch_tac >> `w.rw_coframes = []` by simp[] >> fs[]) >>
  `inl_reach_shared_taint (step_taint s.rc_inst s.rc_state sp s.rc_taint)
     (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
   inl_reach_mem_taint lo w.rw_sites w.rw_dyn (step_taint s.rc_inst s.rc_state sp s.rc_taint)
     (step_taint t.rc_inst t.rc_state tp t.rc_taint)` by
    (imp_res_tac inl_scalar_taint_fields >>
     fs[inl_reach_shared_taint_def, inl_reach_mem_taint_def] >> metis_tac[]) >>
  `s.rc_inst.inst_outputs = [] \/ ?v. s.rc_inst.inst_outputs = [v]` by
    (irule inl_scalar_outputs >> simp[]) >>
  irule scalar_advance_post >> simp[] >> metis_tac[]
QED
