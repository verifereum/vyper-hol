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
  functionInlinerSiteReachOrdinaryPost functionInlinerSiteReachOrdinaryPack
  o1LowerDloadOpaque o1LowerDloadJointScalar unitShapeDefs venomWf words

(* Writes change the ghost bridge only at the corresponding output. *)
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

(* The post package records the semantic facts for these particular cursor
   advances. Saved activations and their ledgers are packed separately. *)
Theorem scalar_advance_post:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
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
  (!out b c x.
     s.rc_inst.inst_outputs = [out] /\ ~retpc_var s.rc_fn out /\
     occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp = NONE /\
     out_prov s.rc_params s.rc_prov s.rc_inst sp = SOME (b,0) /\
     out_prov t.rc_params t.rc_prov t.rc_inst tp = SOME (c,0) /\
     lookup_var out sp = SOME x ==>
     ?y. lookup_var (w.rw_frame.if_var out) tp = SOME y /\ x - n2w b = y - n2w c) /\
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
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                     inl_reach_guarded_def, inl_reach_active_def]) >>
  `s.rc_inst.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.rc_state.vs_fmp` by simp[] >>
  drule_all_then assume_tac inl_reach_checked_next >>
  drule_all inl_reach_ordinary_post_step >>
  simp[occurrence_sites_step_def] >> strip_tac >>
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
  `inl_at_activation vs C' a'` by
    (qpat_assum `inl_at_activation vs C' w.rw_activation` mp_tac >>
     simp_tac (srw_ss()) [inl_at_activation_def, Abbr `a'`, Abbr `tns`] >>
     metis_tac[execution_prefix_next]) >>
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
     irule inl_reach_post_available_shift >>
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
    (simp_tac (srw_ss()) [Abbr `tG`, Abbr `tt`] >> irule scalar_ghost_coframes >>
     qpat_assum `EVERY (\g. inl_reach_frame_ghost _ _ g _ _) (w.rw_frame::w.rw_coframes)`
       (strip_assume_tac o REWRITE_RULE[EVERY_DEF]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`w.rw_frame`, `s.rc_inst`] >> simp[]) >>
  `EVERY (\g. inl_reach_zero_offsets g tG tns) (f'::w.rw_coframes)` by
    (`step_inst 0 C s.rc_inst w.rw_frame.if_state = OK sp` by simp[] >>
     `EVERY (\g. inl_reach_zero_offsets g t.rc_prov t.rc_state)
       (w.rw_frame::w.rw_coframes)` by simp[] >>
     `!out b c x. s.rc_inst.inst_outputs = [out] /\ ~retpc_var w.rw_frame.if_fn out /\
       occurrence_out w.rw_frame.if_owner w.rw_occ_params w.rw_frame.if_occ s.rc_inst sp = NONE /\
       out_prov s.rc_params w.rw_frame.if_prov s.rc_inst sp = SOME (b,0) /\
       out_prov t.rc_params t.rc_prov t.rc_inst tp = SOME (c,0) /\
       lookup_var out sp = SOME x ==>
       ?y. lookup_var (w.rw_frame.if_var out) tp = SOME y /\ x - n2w b = y - n2w c` by simp[] >>
     drule_all inl_reach_zero_offsets_step >>
     disch_then (qspecl_then
       [`SUC t.rc_state.vs_inst_idx`, `SUC s.rc_state.vs_inst_idx`, `tn.t_var`] mp_tac) >>
     simp[Abbr `f'`, Abbr `sn`, Abbr `tns`, Abbr `G`, Abbr `H`, Abbr `tG`]) >>
  unabbrev_all_tac >> fs[]
QED

Triviality scalar_zero_operand:
  inl_reach_zero_offsets f tG t /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = SOME (b,0) /\
  op_prov tG (inl_map_operand f.if_var op) = SOME (c,0) /\
  eval_operand op f.if_state = SOME x /\
  eval_operand (inl_map_operand f.if_var op) t = SOME y ==>
  x - n2w b = y - n2w c
Proof
  Cases_on `op` >>
  simp[op_prov_def, inl_map_operand_def, eval_operand_def, inl_reach_zero_offsets_def] >>
  rename1 `FLOOKUP f.if_occ v = NONE` >>
  strip_tac >>
  first_x_assum (qspecl_then [`v`, `b`, `c`, `x`] mp_tac) >> simp[]
QED

Triviality scalar_zero_assign:
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  inst_wf i /\ MEM i (fn_insts f.if_fn) /\
  i.inst_outputs = [out] /\ j.inst_outputs = [f.if_var out] /\
  ~retpc_var f.if_fn out /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_reach_zero_offsets f tG t /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov PG f.if_prov i sp = SOME (b,0) /\ out_prov tPG tG j tp = SOME (c,0) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  lookup_var out sp = SOME x ==>
  ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  strip_tac >>
  `?op. i.inst_operands = [op]` by
    (qpat_assum `i.inst_opcode = ASSIGN` (fn opth =>
       qpat_assum `inst_wf i`
         (mp_tac o REWRITE_RULE [inst_wf_def, opth])) >>
     simp[LENGTH_EQ_NUM_compute]) >>
  Cases_on `op` >>
  gvs[occurrence_out_def, out_prov_def, first_prov_def, op_prov_def,
      inl_map_operand_def, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  rename1 `i.inst_operands = [Var arg]` >>
  `~retpc_var f.if_fn arg` by metis_tac[non_retpc_assign_input, MEM] >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE, eval_operand_def] >>
  qpat_assum `inl_reach_zero_offsets f tG t`
    (mp_tac o REWRITE_RULE [inl_reach_zero_offsets_def]) >>
  disch_then (qspecl_then [`arg`, `b`, `c`, `v`] mp_tac) >>
  simp[lookup_var_def]
QED

Triviality scalar_zero_param:
  i.inst_opcode = PARAM /\ j.inst_opcode = PARAM /\
  inst_wf i /\
  i.inst_outputs = [out] /\ j.inst_outputs = [f.if_var out] /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  LENGTH HP = LENGTH PG /\
  inl_reach_zero_param_offsets HP PG tPG f.if_state.vs_params target.vs_params /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov PG f.if_prov i sp = SOME (b,0) /\ out_prov tPG tG j tp = SOME (c,0) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j target = OK tp /\
  lookup_var out sp = SOME x ==>
  ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  strip_tac >>
  `?idx. i.inst_operands = [Lit idx]` by
    (qpat_assum `i.inst_opcode = PARAM` (fn opth =>
       qpat_assum `inst_wf i` (mp_tac o REWRITE_RULE [inst_wf_def, opth])) >>
     simp[]) >>
  gvs[occurrence_out_def, out_prov_def, inl_map_operand_def,
      step_inst_base_opcode_eqs, AllCaseEqs(),
      lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  fs[inl_reach_zero_param_offsets_def]
QED

Triviality scalar_zero_affine:
  inl_scalar_affine i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;d] /\ j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  i.inst_outputs = [out] /\ j.inst_outputs = [f.if_var out] /\
  (!op v. MEM op i.inst_operands /\ op = Var v ==> ~retpc_var f.if_fn v) /\
  (!op. MEM op i.inst_operands /\ op_prov f.if_prov op = NONE ==>
    op_prov tG (inl_map_operand f.if_var op) = NONE) /\
  inl_reach_zero_offsets f tG t /\
  eval_operand a f.if_state = SOME u /\ eval_operand d f.if_state = SOME v /\
  eval_operand (inl_map_operand f.if_var a) t = SOME u' /\
  eval_operand (inl_map_operand f.if_var d) t = SOME v' /\
  inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a d u v u' v' /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov PG f.if_prov i sp = SOME (b,0) /\ out_prov tPG tG j tp = SOME (c,0) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  lookup_var out sp = SOME x ==>
  ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  strip_tac >>
  fs[inl_scalar_binary_inputs_def, MEM] >>
  `i.inst_opcode <> ADD ==> i.inst_opcode = SUB` by fs[inl_scalar_affine_def, MEM] >>
  `!h g p q. h = NONE /\ g = NONE /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp) h g {} p q ==> p = q` by
    simp[inl_value_agree_bounded_def, inl_value_agree_def,
         frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
  Cases_on `op_prov f.if_prov d = NONE /\ op_prov f.if_occ d = NONE`
  >- (`v = v' /\ op_prov tG (inl_map_operand f.if_var d) = NONE` by (fs[MEM] >> metis_tac[]) >>
      Cases_on `i.inst_opcode = ADD` >> fs[] >>
      Cases_on `op_prov f.if_prov a` >> Cases_on `op_prov f.if_occ a` >>
      Cases_on `op_prov tG (inl_map_operand f.if_var a)` >>
      gvs[occurrence_out_def, out_prov_def, first_prov_def] >>
      `u - n2w b = u' - n2w c` by metis_tac[scalar_zero_operand] >>
      qpat_assum `u - n2w b = u' - n2w c` (mk_asm "pointer_offsets") >>
      gvs[step_inst_base_opcode_eqs, exec_pure2_def,
          lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      asm_x "pointer_offsets" mp_tac >>
      REWRITE_TAC [WORD_ADD_SUB_SYM, WORD_SUB_SUB3] >>
      simp[WORD_ADD_SUB_SYM] >>
      metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM, word_sub_def]) >>
  `i.inst_opcode = ADD /\ op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE` by metis_tac[] >>
  `u = u' /\ op_prov tG (inl_map_operand f.if_var a) = NONE` by
    (fs[MEM] >> metis_tac[]) >>
  Cases_on `op_prov f.if_prov d` >> Cases_on `op_prov f.if_occ d` >>
  Cases_on `op_prov tG (inl_map_operand f.if_var d)` >>
  gvs[occurrence_out_def, out_prov_def, first_prov_def] >>
  `v - n2w b = v' - n2w c` by metis_tac[scalar_zero_operand] >>
  qpat_assum `v - n2w b = v' - n2w c` (mk_asm "pointer_offsets") >>
  gvs[step_inst_base_opcode_eqs, exec_pure2_def,
      lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  asm_x "pointer_offsets" mp_tac >>
  simp[WORD_ADD_SUB_ASSOC] >>
  metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM, word_sub_def]
QED

Triviality scalar_prov_cases:
  inl_scalar_opcode i.inst_opcode /\ out_prov PG G i post <> NONE ==>
  i.inst_opcode = ASSIGN \/ i.inst_opcode = PARAM \/ inl_scalar_affine i.inst_opcode
Proof
  Cases_on `i.inst_opcode` >>
  simp[inl_scalar_opcode_def, inl_scalar_affine_def, out_prov_def,
       unitShapeDefsTheory.is_read0_opcode_def, frameRelocationScalarStepsTheory.scalar_binary_opcode_def]
QED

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
  >- (mp_tac (SPEC_ALL scalar_zero_param) >> simp[]) >>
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

(* The common post includes unchanged FMPs and parameters, so the ordinary
   packer can reuse the saved boundary at the canonical successor witness. *)
(* The shape and decoded inputs describe the current matched instructions,
   not a source or target postcondition. The only post selected by a caller
   is the one the target guarded constructor actually executed. *)
Theorem inl_reach_next_scalar_post:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  inl_scalar_opcode s.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\ wf_function s.rc_fn /\
  opaque_use_ok s.rc_fn /\ MEM s.rc_inst (fn_insts s.rc_fn) /\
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
  Q.SUBGOAL_THEN `s.rc_inst.inst_outputs = [] \/ ?v. s.rc_inst.inst_outputs = [v]`
    assume_tac >- (irule inl_scalar_outputs >> simp[]) >>
  `s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA /\
   t.rc_inst.inst_opcode <> ALLOCA /\ t.rc_inst.inst_opcode <> DALLOCA` by
    fs[inl_scalar_opcode_def, MEM] >>
  `inl_reach_zero_offsets w.rw_frame t.rc_prov t.rc_state /\
    inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame t.rc_prov t.rc_taint.t_var` by
    fs[EVERY_DEF] >>
  `!out b c x. s.rc_inst.inst_outputs = [out] /\ ~retpc_var s.rc_fn out /\
     occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp = NONE /\
     out_prov s.rc_params s.rc_prov s.rc_inst sp = SOME (b,0) /\
     out_prov t.rc_params t.rc_prov t.rc_inst tp = SOME (c,0) /\
     lookup_var out sp = SOME x ==>
     ?y. lookup_var (w.rw_frame.if_var out) tp = SOME y /\ x - n2w b = y - n2w c` by
    (`!op. MEM op s.rc_inst.inst_operands /\ op_prov w.rw_frame.if_prov op = NONE ==>
        op_prov t.rc_prov (inl_map_operand w.rw_frame.if_var op) = NONE` by
      (rpt strip_tac >>
       `!v. op = Var v ==> v IN FDOM w.rw_frame.if_state.vs_vars` by
         (qx_gen_tac `v` >> disch_tac >>
          `IS_SOME (eval_operand (Var v) w.rw_frame.if_state)` by
            (qpat_assum `EVERY (\a. IS_SOME (eval_operand a s.rc_state)) s.rc_inst.inst_operands`
               (mp_tac o Q.SPEC `op` o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
          fs[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
       Cases_on `op` >> simp[op_prov_def, inl_map_operand_def] >>
       rename1 `FLOOKUP t.rc_prov (w.rw_frame.if_var arg) = NONE` >>
       qpat_assum `inl_reach_frame_ghost _ _ w.rw_frame _ _`
         (mp_tac o Q.SPEC `arg` o REWRITE_RULE[inl_reach_frame_ghost_def]) >>
       fs[op_prov_def, inl_reach_prov_def]) >>
     `s.rc_inst.inst_opcode = PARAM ==>
       LENGTH w.rw_occ_params = LENGTH s.rc_params /\
       inl_reach_zero_param_offsets w.rw_occ_params s.rc_params t.rc_params s.rc_state.vs_params
         t.rc_state.vs_params` by
       (disch_tac >> `w.rw_coframes = []` by simp[] >>
        fs[occurrence_annotation_ok_def, LIST_REL_EL_EQN]) >>
     mp_tac (Q.INST [`f` |-> `w.rw_frame`, `fs` |-> `w.rw_coframes`, `i` |-> `s.rc_inst`,
       `j` |-> `t.rc_inst`, `target` |-> `t.rc_state`, `sites` |-> `w.rw_sites`, `dyn` |-> `w.rw_dyn`,
       `HP` |-> `w.rw_occ_params`, `PG` |-> `s.rc_params`, `tPG` |-> `t.rc_params`,
       `tG` |-> `t.rc_prov`, `tn` |-> `s.rc_taint`]
       (SPEC_ALL inl_scalar_zero_output)) >>
     simp[]) >>
  irule scalar_advance_post >> simp[] >> metis_tac[]
QED

(* Retain the aligned interface as a projection at the same replay cursors. *)
