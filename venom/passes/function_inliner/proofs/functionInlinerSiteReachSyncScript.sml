Theory functionInlinerSiteReachSync
Ancestors
  memLocDefs codegenRel
  simplifyCfgFramePrefixes simplifyCfgMergeSemantics
  frameRelocationCopyTaint functionInlinerSiteStep
  frameRawProjection o1ContractSimplifyCfgSrcFrame simplifyCfgAvailability contextRawReachable allocaFrontierBound unitShapeDefs
  functionInlinerSiteGuard functionInlinerSiteRun functionInlinerSiteShape functionInlinerSiteRel
  functionInlinerContract o1LowerDloadOccurrence o1LowerDloadSourceEntry
  o1LowerDloadEntryFetch o1PassContract frameJointTransition frameExecutionPrefix
  frameOriginHistory
  contextCodegenRel ctxLookupAgree ctxLookupAgreeHelpers unitTransformDefs
  ptrDiscipline venomInst venomWf venomState finite_map pred_set words list arithmetic

Theorem inl_reach_source_shape:
  inliner_shape_ok C /\ frame_reachable vs C stk PG G tn fn i s ==>
  MEM fn (reachable_ctx C).ctx_functions /\ MEM i (fn_insts fn) /\
  o1_fn_shape (reachable_ctx C) fn /\ wf_function fn /\ fn_inst_wf fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ opaque_use_ok fn /\
  inst_wf i /\ label_positions_ok i
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule_all frame_reachable_raw >> strip_tac >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf] >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  drule_then strip_assume_tac raw_reachable_members >>
  fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >>
  metis_tac[o1_fn_shape_def, inst_shape_ok_def]
QED

Theorem inl_reach_source_cursor:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  i.inst_opcode <> PHI /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
Proof
  strip_tac >> drule_all inl_reach_source_shape >> strip_tac >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i s` by
    (irule scfg_frame_reachable_entry_root >>
     drule_then strip_assume_tac inliner_shape_context_functions >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  conj_tac
  >- (drule_all scfg_frame_reach_decompose >> strip_tac >>
      metis_tac[scfg_wf_prefix_instruction_nonphi]) >>
  metis_tac[scfg_frame_operand_defined, scfg_frame_reach_decompose,
            scfg_wf_prefix_instruction_nonphi]
QED

Theorem inl_reach_nonphi_source:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  label_positions_ok i /\ opaque_use_ok fn /\ wf_function fn /\ inst_wf i /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
Proof
  strip_tac >> drule_all inl_reach_source_shape >> strip_tac >>
  metis_tac[inl_reach_source_cursor]
QED

Datatype:
  inl_reach_cursor = <| rc_stack : call_frame list;
                         rc_params : (num # num) option list;
                         rc_prov : (string, num # num) fmap;
                         rc_taint : taint;
                         rc_fn : ir_function;
                         rc_inst : instruction;
                         rc_state : venom_state |>
End

Datatype:
  inl_reach_witness = <| rw_next : num;
                          rw_owner : num;
                          rw_occ_stack : occurrence_frame list;
                          rw_births : (num # num, num # num) fmap;
                          rw_occ_params : (num # num) option list;
                          rw_occ : (string, num # num) fmap;
                          rw_frame : inl_frame;
                          rw_coframes : inl_frame list;
                          rw_activation : inl_activation;
                          rw_suspended : (inl_frame # inl_frame list # inl_activation) list;
                          rw_sites : (num # num, num # num # num) fmap;
                          rw_dyn : (num # num, num) fmap |>
End

Definition inl_reach_guarded_def:
  inl_reach_guarded vs C c <=>
    guarded_frame_reachable vs C c.rc_stack c.rc_params c.rc_prov
      c.rc_taint c.rc_fn c.rc_inst c.rc_state
End

Definition inl_reach_active_def:
  inl_reach_active c <=> active_inst c.rc_fn c.rc_inst c.rc_state
End

(* Occurrence-based provenance wins over the base/size lookup. Zero-sized
   non-occurrence pointers need not have an entry in the dynamic map. *)
Definition inl_reach_prov_def:
  inl_reach_prov sites dyn h g tg <=>
    case g of
      NONE => tg = NONE
    | SOME (b,z) => ?c. tg = SOME (c,z) /\
        (case h of
           SOME id => FLOOKUP sites id = SOME (b,c,z)
         | NONE => FLOOKUP dyn (b,z) = SOME c \/ z = 0)
End

Definition inl_reach_param_ghost_def:
  inl_reach_param_ghost sites dyn HP PG tPG <=>
    LENGTH HP = LENGTH PG /\
    LIST_REL (\(h,g) tg. inl_reach_prov sites dyn h g tg) (ZIP (HP,PG)) tPG
End

(* Only bindings belonging to the source activation are compared. The
   target environment may also contain dead bindings from earlier calls. *)
Definition inl_reach_frame_ghost_def:
  inl_reach_frame_ghost sites dyn f tG tv <=>
    !v. v IN FDOM f.if_state.vs_vars ==>
      inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
        (FLOOKUP tG (f.if_var v)) /\
      op_taint (entry_taint with t_var := tv) (Var (f.if_var v)) SUBSET
      op_taint (entry_taint with t_var := f.if_tvar) (Var v)
End

Definition inl_reach_shared_taint_def:
  inl_reach_shared_taint tn tt <=>
    tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans /\
    tt.t_imm SUBSET tn.t_imm
End

(* Pull taint back along byte locations, not along raw absolute addresses
   above the fixed region. *)
Definition inl_reach_mem_taint_def:
  inl_reach_mem_taint lo sites dyn tn tt <=>
    (!a. a < lo /\ a IN tt.t_mem ==> a IN tn.t_mem) /\
    (!id b c z j. FLOOKUP sites id = SOME (b,c,z) /\
      j < z /\ c + j IN tt.t_mem ==> b + j IN tn.t_mem) /\
    (!b c z j. FLOOKUP dyn (b,z) = SOME c /\
      j < z /\ c + j IN tt.t_mem ==> b + j IN tn.t_mem)
End

Theorem inl_reach_mem_taint_demand:
  inl_reach_mem_taint lo sites dyn tn tt <=>
  demand_taint (inl_memory_demand sites dyn lo {}) tn.t_mem tt.t_mem
Proof
  simp[inl_reach_mem_taint_def, demand_taint_def, inl_memory_demand_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

(* Each suspended target activation represents one source activation or
   a clone and its source caller. The target's saved ghost data are those
   of the actual corresponding call frame, not new existential witnesses. *)
Definition inl_reach_saved_def:
  (inl_reach_saved sites dyn stk U [] tstk <=>
    stk = [] /\ U = [] /\ tstk = []) /\
  (inl_reach_saved sites dyn stk U ((f,fs,a)::rest) tstk <=>
    ?cf stk' ofr U' tf tstk'.
      stk = cf::stk' /\ U = ofr::U' /\ tstk = tf::tstk' /\
      tf.cf_fn = a.ia_fn /\ tf.cf_inst = a.ia_inst /\ tf.cf_state = a.ia_state /\
      inl_saved_frame f cf ofr /\
      EVERY (\g. inl_reach_frame_ghost sites dyn g tf.cf_prov tf.cf_tvar) (f::fs) /\
      case fs of
        [] => inl_reach_param_ghost sites dyn ofr.of_params cf.cf_params tf.cf_params /\
              inl_reach_saved sites dyn stk' U' rest tstk'
      | [g] => ?cg stk'' og U''.
          stk' = cg::stk'' /\ U' = og::U'' /\ inl_saved_frame g cg og /\
          inl_reach_param_ghost sites dyn og.of_params cg.cf_params tf.cf_params /\
          inl_reach_saved sites dyn stk'' U'' rest tstk'
      | _ => F)
End

Definition inl_reach_aligned_def:
  inl_reach_aligned vs C C' lo D site s t w <=>
    inl_reach_guarded vs C s /\ inl_reach_active s /\ inl_reach_active t /\
    inl_site_boundary vs C C' lo D site
      (JointConfig s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn
        s.rc_inst s.rc_state [] FEMPTY [] [])
      w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
      w.rw_frame w.rw_coframes w.rw_activation w.rw_suspended w.rw_sites w.rw_dyn /\
    occurrence_annotation_ok (dyn_floor C vs)
      w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
      s.rc_stack s.rc_params s.rc_prov s.rc_state /\
    w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_inst = t.rc_inst /\
    w.rw_activation.ia_state = t.rc_state /\
    EVERY (\f. inl_reach_frame_ghost w.rw_sites w.rw_dyn f
                   t.rc_prov t.rc_taint.t_var) (w.rw_frame::w.rw_coframes) /\
    inl_reach_shared_taint s.rc_taint t.rc_taint /\
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\
    case w.rw_coframes of
      [] =>
        inl_reach_param_ghost w.rw_sites w.rw_dyn w.rw_occ_params s.rc_params t.rc_params /\
        inl_reach_saved w.rw_sites w.rw_dyn s.rc_stack w.rw_occ_stack
          w.rw_suspended t.rc_stack
    | [g] =>
        ?cf stk ofr U. s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
          inl_saved_frame g cf ofr /\
          inl_reach_param_ghost w.rw_sites w.rw_dyn ofr.of_params cf.cf_params t.rc_params /\
          inl_reach_saved w.rw_sites w.rw_dyn stk U w.rw_suspended t.rc_stack
    | _ => F
End

Theorem inl_reach_saved_caller_position:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk ==>
  cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
  cf.cf_state.vs_inst_idx = site.site_index
Proof
  strip_tac >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, inl_saved_frame_def,
     inl_site_frame_position_def] >> metis_tac[]
QED

(* Before jumping to the continuation, a rewritten return executes a
   finite prefix of ASSIGNs. Retain the original pre-return pair. *)
Definition inl_reach_copy_steps_def:
  (inl_reach_copy_steps C 0 first t <=> t = first) /\
  (inl_reach_copy_steps C (SUC k) first t <=>
    ?p fuel post. inl_reach_copy_steps C k first p /\
      inl_reach_active p /\ p.rc_inst.inst_opcode = ASSIGN /\
      step_inst fuel C p.rc_inst p.rc_state = OK post /\
      t.rc_fn = p.rc_fn /\ t.rc_stack = p.rc_stack /\ t.rc_params = p.rc_params /\
      t.rc_state = post with vs_inst_idx := SUC p.rc_state.vs_inst_idx /\
      t.rc_prov = step_prov p.rc_params p.rc_prov p.rc_inst post /\
      t.rc_taint = step_taint p.rc_inst p.rc_state post p.rc_taint /\
      inl_reach_active t)
End

Definition inl_reach_copy_view_def:
  inl_reach_copy_view k outs g =
    let keep = COMPL (set (TAKE k outs)) in
    g with <| if_state := g.if_state with vs_vars := DRESTRICT g.if_state.vs_vars keep;
              if_occ := DRESTRICT g.if_occ keep;
              if_prov := DRESTRICT g.if_prov keep;
              if_tvar := DRESTRICT g.if_tvar keep |>
End

Definition inl_reach_return_copy_def:
  inl_reach_return_copy vs C C' lo D site t s first w k <=>
    inl_reach_aligned vs C C' lo D site s first w /\
    MEM s.rc_inst.inst_opcode [RET; RETFMP] /\
    ?g cf stk view. w.rw_coframes = [g] /\ s.rc_stack = cf::stk /\
      0 < k /\ k <= LENGTH cf.cf_inst.inst_outputs /\
      inl_reach_copy_steps C' k first t /\
      view = inl_reach_copy_view k cf.cf_inst.inst_outputs g /\
      inl_vars_agree w.rw_sites w.rw_dyn view t.rc_state /\
      inl_reach_frame_ghost w.rw_sites w.rw_dyn view t.rc_prov t.rc_taint.t_var
End

Definition inliner_cut_safe_window_def:
  inliner_cut_safe_window fn s <=>
    ?bb i j.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\ i < s.vs_inst_idx /\ s.vs_inst_idx <= j /\
      revert_forward_pair
        (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j - i)
End

Definition inl_reach_sync_def:
  inl_reach_sync vs C C' lo D site t <=>
    (?s w. inl_reach_aligned vs C C' lo D site s t w) \/
    (?s first w k. inl_reach_return_copy vs C C' lo D site t s first w k) \/
    inliner_cut_safe_window t.rc_fn t.rc_state
End

Theorem inl_reach_root_source[local]:
  inliner_shape_ok C /\ C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl ==>
  wf_function fn /\ enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\ ?i. active_inst fn i (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  simp[LET_THM] >> strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf] >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[fcg_analyze_entry_reachable]) >>
  `o1_fn_shape (reachable_ctx C) fn` by metis_tac[inliner_reachable_fn_shape] >>
  fs[o1_fn_shape_def] >>
  `enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
                   (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` by
    metis_tac[dload_no_phi_entry] >>
  simp[] >> metis_tac[ld_wf_enters_block_fetch]
QED

Theorem inl_reach_root_target[local]:
  inl_site_layout C C' id ist ist' site /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\ wf_function fn /\
  enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
                  (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label tf = SOME tlbl /\
  enters_block tf (vs with <|vs_prev_bb := NONE; vs_current_bb := tlbl; vs_inst_idx := 0|>) t ==>
    t = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
    tf = (if fn = site.site_caller then site.site_target else fn) /\
    fn_entry_label tf = SOME lbl
Proof
  strip_tac >>
  fs[inl_site_layout_def, LET_THM] >>
  `name = site.site_caller.fn_name <=> fn = site.site_caller` by
    metis_tac[lookup_function_selected_name, optionTheory.SOME_11] >>
  `tf = (if fn = site.site_caller then site.site_target else fn)` by
    (qpat_assum `!nm. lookup_function nm C'.ctx_functions = _`
       (mp_tac o Q.SPEC `name`) >> simp[] >> IF_CASES_TAC >> simp[]) >>
  qabbrev_tac `entry = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_label tf = SOME lbl /\ enters_block tf entry entry` by
    (Cases_on `fn = site.site_caller` >> gvs[] >>
     `entry.vs_current_bb = lbl /\ entry.vs_prev_bb = NONE` by simp[Abbr`entry`] >>
     drule_all inl_site_caller_entry >> simp[]) >>
  `tlbl = lbl` by gvs[] >>
  fs[Abbr`entry`, enters_block_def] >> gvs[]
QED

(* The existing boundary theorem existentially chooses the target
   activation. Rebase at entry to the activation of the target rule. *)
Theorem inl_reach_boundary_rebase[local]:
  inl_site_boundary vs C C' lo D site
    (JointConfig [] [] FEMPTY entry_taint fn i s oms om hs h)
    1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
  s.vs_vars = FEMPTY /\ s.vs_allocas = FEMPTY /\ s.vs_inst_idx = 0 /\
  inl_at_activation vs C' a' /\ a'.ia_state = s /\
  a'.ia_fn = (if fn = site.site_caller then site.site_target else fn) ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig [] [] FEMPTY entry_taint fn i s [] FEMPTY [] [])
    1 0 [] FEMPTY [] FEMPTY f [] a' [] FEMPTY FEMPTY
Proof
  simp[inl_site_boundary_def, inl_site_frame_position_def, inl_saved_activations_def] >>
  strip_tac >>
  `f.if_var = I /\ f.if_alloca_id = I` by fs[] >>
  `inl_R lo D entry_taint FEMPTY FEMPTY (inl_site_clone_ids site) [f] f.if_state` by
    (irule inl_R_initial >> simp[]) >>
  simp[inl_caller_pc_def, LET_THM, inl_available_def, lookup_var_def,
       inl_param_values_def, inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def] >>
  Cases_on `fn = site.site_caller` >> fs[inl_dynamic_geometry_def] >>
  metis_tac[]
QED

Theorem inl_reach_entry_aligned[local]:
  inl_site_layout C C' id ist ist' site /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label fn = SOME lbl /\ fn_entry_label tf = SOME lbl /\
  e = (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  enters_block fn e e /\ active_inst fn i e /\
  enters_block tf e e /\ active_inst tf ti e /\
  tf = (if fn = site.site_caller then site.site_target else fn) /\
  vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C ==> lo <= dyn_floor C vs) ==>
  ?s w. inl_reach_aligned vs C C' lo D site s
    <|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
      rc_fn := tf; rc_inst := ti; rc_state := e|> w
Proof
  strip_tac >>
  qabbrev_tac `q = JointConfig [] [] FEMPTY entry_taint fn i e [] FEMPTY []
      [OriginInitial e; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY i e)]` >>
  `?f a. inl_site_boundary vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
        f [] a [] FEMPTY FEMPTY` by
    (`joint_initial vs C q` by
       (gvs[Abbr`q`] >> irule joint_initial_entry >> simp[] >> metis_tac[]) >>
     irule inl_site_boundary_initial >> simp[] >>
     simp[inl_site_component_equality] >> qexistsl_tac [`ist`, `ist'`, `id`] >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     gvs[]) >>
  qabbrev_tac `at = <|ia_fn := tf; ia_entry := e; ia_inst := ti; ia_state := e|>` >>
  `inl_at_activation vs C' at` by
    (simp[Abbr`at`, inl_at_activation_def] >>
     conj_tac >- (simp[] >> metis_tac[inl_pending_context_root]) >>
     metis_tac[execution_prefix_entry]) >>
  `inl_site_boundary vs C C' lo D site
    (JointConfig [] [] FEMPTY entry_taint fn i e [] FEMPTY [] [])
    1 0 [] FEMPTY [] FEMPTY f [] at [] FEMPTY FEMPTY` by
    (fs[Abbr`q`] >> irule inl_reach_boundary_rebase >>
     simp[Abbr`at`] >> metis_tac[]) >>
  qexistsl_tac [
    `<|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
       rc_fn := fn; rc_inst := i; rc_state := e|>`,
    `<|rw_next := 1; rw_owner := 0; rw_occ_stack := []; rw_births := FEMPTY;
       rw_occ_params := []; rw_occ := FEMPTY; rw_frame := f; rw_coframes := [];
       rw_activation := at; rw_suspended := []; rw_sites := FEMPTY; rw_dyn := FEMPTY|>`] >>
  simp[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def,
       inl_reach_param_ghost_def, inl_reach_saved_def, Abbr`at`] >>
  conj_tac
  >- (simp[] >> metis_tac[guarded_frame_reachable_entry]) >>
  gvs[inl_site_boundary_def] >>
  simp[occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       occurrence_env_ok_def, occurrence_saved_ok_def, entry_taint_def,
       inl_reach_frame_ghost_def, inl_reach_shared_taint_def, inl_reach_mem_taint_def]
QED

Theorem inl_reach_sync_entry:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ inl_site_layout C C' id ist ist' site /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label tf = SOME tlbl /\
  enters_block tf (vs with <|vs_prev_bb := NONE; vs_current_bb := tlbl; vs_inst_idx := 0|>) t /\
  active_inst tf ti t /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inl_reach_sync vs C C' lo D site
    <|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
      rc_fn := tf; rc_inst := ti; rc_state := t|>
Proof
  strip_tac >>
  `inliner_shape_ok C /\ (?fn lbl. C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl)` by
    (`C'.ctx_entry = C.ctx_entry` by fs[inl_site_layout_def, LET_THM] >>
     fs[inliner_guarded_site_inv_def] >> metis_tac[]) >>
  qabbrev_tac `e = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `wf_function fn /\ enters_block fn e e /\ ?i. active_inst fn i e` by
    (simp[Abbr`e`] >> drule_all inl_reach_root_source >> simp[]) >>
  `t = e /\ tf = (if fn = site.site_caller then site.site_target else fn) /\
   fn_entry_label tf = SOME lbl` by
    (fs[Abbr`e`] >> drule_all inl_reach_root_target >> simp[]) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `(ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (strip_tac >> drule_all inline_at_site_has_dalloca >> gvs[]) >>
  `(ctx_has_dalloca C ==> lo <= dyn_floor C vs)` by
    (strip_tac >> fs[inliner_guarded_access_def, dyn_floor_def] >> decide_tac) >>
  qpat_x_assum `C' = C with ctx_functions := fns` kall_tac >>
  simp[inl_reach_sync_def] >> disj1_tac >>
  irule inl_reach_entry_aligned >> gvs[Abbr`e`] >> metis_tac[]
QED

Theorem inl_reach_range_source_bounds:
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges
                             else source_memory_read_ranges) i s) /\
  len <> 0 /\ access_ok lo G f i s /\ ~in_revert_forward f s ==>
  (op_prov G ops.iao_ofst = NONE ==> off + len <= lo) /\
  (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= off /\ off+len <= b+z)
Proof
  strip_tac >>
  `lo < off+len \/ op_prov G ops.iao_ofst <> NONE ==>
   ?v b z. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,z) /\
       b <= off /\ off + len <= b+z` by
    (Cases_on `writing` >> fs[access_ok_def] >> metis_tac[optionTheory.SOME_11]) >>
  Cases_on `ops.iao_ofst` >> fs[op_prov_def] >>
  rename1 `FLOOKUP G v = NONE ==> _` >>
  Cases_on `FLOOKUP G v` >> gvs[NOT_LESS] >> metis_tac[]
QED

Theorem inl_reach_range_guard:
  inliner_guarded_access lo C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  ?f. access_ok lo G f i s /\ ~in_revert_forward f s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_guarded_ordinary_access >> strip_tac >>
  qexists_tac `fn with fn_blocks := []` >>
  simp[in_revert_forward_def, lookup_block_def, FIND_thm]
QED
