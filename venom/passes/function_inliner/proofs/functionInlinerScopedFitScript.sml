Theory functionInlinerScopedFit
Ancestors
  functionInlinerScopedRoom functionInlinerSiteFitAllocNext
  functionInlinerSiteFitHistory functionInlinerSiteRel functionInlinerSiteRun
  functionInlinerSiteStep frameExecutionPrefix contextCodegenRel venomExecSemantics venomState
  venomInst finite_map pred_set arithmetic list
  loweringCallBudgetHistory extendRestoreGeometry

Definition inl_live_frame_projection_def:
  inl_live_frame_projection omitted f s G H tv <=>
    f.if_state = s with vs_vars := DRESTRICT s.vs_vars (COMPL omitted) /\
    f.if_occ = DRESTRICT H (COMPL omitted) /\
    f.if_prov = DRESTRICT G (COMPL omitted) /\
    f.if_tvar = DRESTRICT tv (COMPL omitted)
End

(* The source cursor stays concrete. Only the current simulation frame omits
   dead bindings. Saved call boundaries keep their existing fit witnesses. *)
Definition inl_scoped_fit_def:
  inl_scoped_fit omitted vs C C' lo D site stk tn fn entry i s G H
    f fs a suspended U sites dyn <=>
    execution_prefix C fn entry i s /\ f.if_fn = fn /\
    inl_live_frame_projection omitted f s G H tn.t_var /\
    inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
    EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
    inl_fit_history vs C C' lo D site a fs suspended stk U sites dyn
End

Triviality inl_live_frame_next_restore:
  inl_live_frame_projection omitted f s G H tv ==>
  inl_live_frame_projection (omitted UNION removed)
    ((inl_scratch_pop_frame removed b f) with
      if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)
    (next_inst (s with vs_fmp := b)) G H tv
Proof
  simp[inl_live_frame_projection_def, inl_scratch_pop_frame_def, next_inst_def,
       DRESTRICT_DRESTRICT, COMPL_UNION, INTER_COMM]
QED

Triviality inl_scoped_fit_available_restore:
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) ==>
  EVERY (\g. inl_available g.if_var g.if_state (next_inst (t with vs_fmp := c)))
    (((inl_scratch_pop_frame removed b f) with
      if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)::fs)
Proof
  simp[EVERY_MEM, inl_available_def, inl_scratch_pop_frame_def, next_inst_def,
       lookup_var_def, FLOOKUP_DRESTRICT] >>
  strip_tac >> gen_tac >> Cases_on `v IN removed` >> simp[]
QED

Theorem inl_scoped_fit_restore_frame_next:
  active_inst fn i s /\ f.if_fn = fn /\
  inl_live_frame_projection omitted f s G H tn.t_var /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
  a.ia_inst.inst_opcode = SETFMP /\
  a.ia_inst.inst_operands = [Var (f.if_var v)] /\ a.ia_inst.inst_outputs = [] /\
  (fs = [] ==> a.ia_inst = i) /\
  lookup_var v f.if_state = SOME b /\ lookup_var (f.if_var v) a.ia_state = SOME c /\
  w2n b <= w2n c /\ saved SUBMAP dyn /\
  inl_scratch_live_values removed saved dyn f a.ia_state c /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g a.ia_state c) fs /\
  active_inst fn ni (next_inst s) ==>
  step_inst fuel C i s = OK (s with vs_fmp := b) /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK (a.ia_state with vs_fmp := c) /\
  ?na. na.ia_state = next_inst (a.ia_state with vs_fmp := c) /\
       na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
       inl_at_activation vs C' na /\
       inl_site_frame_position site
         ((inl_scratch_pop_frame removed b f) with
           if_state := next_inst (inl_scratch_pop_frame removed b f).if_state) fs na /\
       inl_live_frame_projection (omitted UNION removed)
         ((inl_scratch_pop_frame removed b f) with
           if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)
         (next_inst (s with vs_fmp := b)) G H tn.t_var /\
       inl_R lo D tn sites saved (inl_site_clone_ids site)
         (((inl_scratch_pop_frame removed b f) with
           if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)::fs)
         na.ia_state /\
       EVERY (\p. inl_available p.if_var p.if_state na.ia_state)
         (((inl_scratch_pop_frame removed b f) with
           if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)::fs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_R_scratch_restore_step >> strip_tac >>
  `lookup_var v s = SOME b` by
    gvs[inl_live_frame_projection_def, lookup_var_def, FLOOKUP_DRESTRICT,
        AllCaseEqs()] >>
  `step_inst fuel C i s = OK (s with vs_fmp := b)` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def] >>
  simp[] >>
  conj_tac
  >- simp[step_inst_non_invoke] >>
  `active_inst f.if_fn i f.if_state /\
   active_inst fn ni (next_inst (f.if_state with vs_fmp := b))` by
    (gvs[inl_live_frame_projection_def, next_inst_def, active_inst_def] >>
     metis_tac[]) >>
  `?na. inl_at_activation vs C' na /\
        inl_site_frame_position site
          (f with if_state := next_inst (f.if_state with vs_fmp := b)) fs na /\
        na.ia_state = next_inst (a.ia_state with vs_fmp := c) /\
        na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry` by
    (mp_tac (Q.INST [
       `C` |-> `C`, `C'` |-> `C'`, `id` |-> `id`, `ist` |-> `ist`,
       `ist'` |-> `ist'`, `site` |-> `site`, `vs` |-> `vs`, `a` |-> `a`,
       `f` |-> `f`, `fs` |-> `fs`, `i` |-> `i`, `fuel` |-> `fuel`,
       `tfuel` |-> `tfuel`, `ni` |-> `ni`,
       `sp` |-> `f.if_state with vs_fmp := b`,
       `tp` |-> `a.ia_state with vs_fmp := c`]
       (SPEC_ALL inl_fit_value_next_position)) >>
     fs[next_inst_def, ADD1, step_inst_non_invoke, is_terminator_def]) >>
  qexists_tac `na` >> simp[] >>
  `inl_live_frame_projection (omitted UNION removed)
    ((inl_scratch_pop_frame removed b f) with
      if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)
    (next_inst (s with vs_fmp := b)) G H tn.t_var`
    by metis_tac[inl_live_frame_next_restore] >>
  `EVERY (\g. inl_available g.if_var g.if_state (next_inst (a.ia_state with vs_fmp := c)))
    (((inl_scratch_pop_frame removed b f) with
      if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)::fs)`
    by (irule inl_scoped_fit_available_restore >> simp[]) >>
  qpat_assum `inl_R _ _ _ _ saved _ (inl_scratch_pop_frame _ _ _::_) _`
    (assume_tac o MATCH_MP inl_R_next_inst) >>
  gvs[] >>
  Cases_on `fs` >>
  fs[inl_scratch_pop_frame_def, inl_site_frame_position_def,
     inl_caller_pc_def, inl_clone_pc_def, next_inst_def] >>
  gvs[AllCaseEqs()]
QED

Theorem inl_scoped_fit_restore_next:
  inl_scoped_fit omitted vs C C' lo D site stk tn fn entry i s G H
    f fs a suspended U sites dyn /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
  a.ia_inst.inst_opcode = SETFMP /\
  a.ia_inst.inst_operands = [Var (f.if_var v)] /\ a.ia_inst.inst_outputs = [] /\
  (fs = [] ==> a.ia_inst = i) /\
  lookup_var v f.if_state = SOME b /\ lookup_var (f.if_var v) a.ia_state = SOME c /\
  w2n b <= w2n c /\ saved SUBMAP dyn /\
  inl_scratch_live_values removed saved dyn f a.ia_state c /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g a.ia_state c) fs /\
  inl_fit_history vs C C' lo D site opening fs suspended stk U sites saved /\
  opening.ia_fn = a.ia_fn /\ opening.ia_entry = a.ia_entry /\
  opening.ia_state.vs_params = a.ia_state.vs_params /\ opening.ia_state.vs_fmp = c /\
  active_inst fn ni (next_inst s) ==>
  step_inst fuel C i s = OK (s with vs_fmp := b) /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK (a.ia_state with vs_fmp := c) /\
  ?na. na.ia_state = next_inst (a.ia_state with vs_fmp := c) /\
       na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
       inl_scoped_fit (omitted UNION removed) vs C C' lo D site stk tn fn entry ni
         (next_inst (s with vs_fmp := b)) G H
         ((inl_scratch_pop_frame removed b f) with
           if_state := next_inst (inl_scratch_pop_frame removed b f).if_state)
         fs na suspended U sites saved
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_scoped_fit_def] >>
  drule execution_prefix_active >> strip_tac >>
  mp_tac (SPEC_ALL inl_scoped_fit_restore_frame_next) >>
  impl_tac >- simp[] >>
  strip_tac >>
  simp[] >>
  `execution_prefix C fn entry ni (next_inst (s with vs_fmp := b))` by
    (mp_tac (Q.SPECL [`C`, `fn`, `entry`, `i`, `s`, `ni`,
       `s with vs_fmp := b`, `fuel`] execution_prefix_next) >>
     fs[next_inst_def, ADD1, active_inst_def, is_terminator_def] >> metis_tac[]) >>
  qexists_tac `na` >> gvs[inl_scoped_fit_def, inl_scratch_pop_frame_def] >>
  irule inl_fit_history_close_restore >>
  qexistsl_tac [`opening`, `sites`] >> simp[next_inst_def]
QED

Theorem inl_scoped_fit_nop_next:
  inl_scoped_fit omitted vs C C' lo D site stk tn fn entry i s G H
    f fs a suspended U sites dyn /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  i.inst_opcode = NOP /\ a.ia_inst.inst_opcode = NOP /\
  (fs = [] ==> a.ia_inst = i) /\ active_inst fn ni (next_inst s) ==>
  step_inst fuel C i s = OK s /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK a.ia_state /\
  ?na. na.ia_state = next_inst a.ia_state /\
       na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
       inl_scoped_fit omitted vs C C' lo D site stk tn fn entry ni
         (next_inst s) G H (f with if_state := next_inst f.if_state)
         fs na suspended U sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_scoped_fit_def] >>
  drule execution_prefix_active >> strip_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  `active_inst fn i f.if_state /\ active_inst fn ni (next_inst f.if_state)` by
    (gvs[inl_live_frame_projection_def, next_inst_def, active_inst_def] >>
     metis_tac[]) >>
  `?na. inl_at_activation vs C' na /\
        inl_site_frame_position site (f with if_state := next_inst f.if_state) fs na /\
        na.ia_state = next_inst a.ia_state /\
        na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry` by
    (mp_tac (Q.INST [
       `C` |-> `C`, `C'` |-> `C'`, `id` |-> `id`, `ist` |-> `ist`,
       `ist'` |-> `ist'`, `site` |-> `site`, `vs` |-> `vs`, `a` |-> `a`,
       `f` |-> `f`, `fs` |-> `fs`, `i` |-> `i`, `fuel` |-> `fuel`,
       `tfuel` |-> `tfuel`, `ni` |-> `ni`,
       `sp` |-> `f.if_state`, `tp` |-> `a.ia_state`]
       (SPEC_ALL inl_fit_value_next_position)) >>
     fs[next_inst_def, ADD1, step_inst_non_invoke, step_inst_base_opcode_eqs,
        is_terminator_def]) >>
  `execution_prefix C fn entry ni (next_inst s)` by
    (mp_tac (Q.SPECL [`C`, `fn`, `entry`, `i`, `s`, `ni`, `s`, `fuel`]
       execution_prefix_next) >>
     fs[next_inst_def, ADD1, step_inst_non_invoke, step_inst_base_opcode_eqs,
        is_terminator_def]) >>
  qexists_tac `na` >> simp[inl_scoped_fit_def] >>
  drule inl_R_next_inst >> strip_tac >> simp[] >>
  conj_tac >- fs[inl_live_frame_projection_def, next_inst_def] >>
  conj_tac >-
    fs[EVERY_MEM, inl_available_def, next_inst_def, lookup_var_def] >>
  irule inl_fit_history_close_restore >>
  qexistsl_tac [`a`, `sites`] >> simp[next_inst_def]
QED

Theorem inl_scoped_fit_restore_interior_nop_next:
  inl_scoped_fit omitted vs C C' lo D site stk tn p.bp_fn entry i p.bp_state G H
    f fs a suspended U sites dyn /\
  inl_site_layout C C' id ist ist' site /\ wf_function p.bp_fn /\
  i.inst_opcode = NOP /\ a.ia_inst.inst_opcode = NOP /\
  (fs = [] ==> a.ia_inst = i) /\
  active_inst p.bp_fn ni (next_inst p.bp_state) /\
  inl_room_history_restore h pair p n opening k mids closing r /\
  q = p with bp_state := next_inst p.bp_state /\
  (!j. active_inst q.bp_fn j q.bp_state ==> j.inst_opcode <> DALLOCA) /\
  lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
  q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
  inl_restore_inside opening k mids closing r bb q.bp_state.vs_inst_idx ==>
  step_inst fuel C i p.bp_state = OK p.bp_state /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK a.ia_state /\
  inl_room_history_restore
    (h ++ [BudgetStep (LENGTH h) p i fuel (OK p.bp_state) q])
    (\j. if j = n then SUC (LENGTH h) else pair j) q n opening k mids closing r /\
  ?na. na.ia_state = next_inst a.ia_state /\
       na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
       inl_scoped_fit omitted vs C C' lo D site stk tn q.bp_fn entry ni q.bp_state G H
         (f with if_state := next_inst f.if_state) fs na suspended U sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_room_history_restore
    (h ++ [BudgetStep (LENGTH h) p i fuel (OK p.bp_state) q])
    (\j. if j = n then SUC (LENGTH h) else pair j) q n opening k mids closing r` by
    (irule inl_room_history_restore_advance >> gvs[]) >>
  simp[] >>
  drule_all inl_scoped_fit_nop_next >> fs[]
QED
