Theory functionInlinerSiteRun
Ancestors
  functionInlinerSiteRel functionInlinerSiteStep o1LowerDloadRangeTransport
  o1LowerDloadRelocationKernel o1PassContract functionInlinerSiteInv
  o1ContractSimplifyCfgSrcFrame lowerDloadConfiguredOrigins contextCodegenRel
  functionInlinerPhiTransport functionInlinerSiteLayout
  ptrDiscipline list rich_list venomExecSemantics venomExecProofs venomState
  venomInst words frameRelocationDemand frameFiniteExecution returndataForwardReadback
  frameExecutionPrefix lowerDloadPtrRawReachable venomInstProofs passSimulationDefs
  cfgTransform frameFiniteControl frameFiniteJointTrace frameFiniteJointDecoration
  frameJointTransition frameDecorationComplete o1LowerDloadRootEntry
  functionInlinerContract venomWf finite_map pred_set frameRelocationPhi
  ptrPhiUpdate simplifyCfgFragments

Definition inl_active_result_def:
  inl_active_result C fn s r <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      ((finite_block C bb s r /\ (!u. r <> OK u)) \/
       ?u. finite_block C bb s (OK u) /\ ~u.vs_halted /\ finite_run C fn u r)
End

Theorem inl_active_result_entry:
  enters_block fn s a /\ inl_active_result C fn a r ==> finite_run C fn s r
Proof
  simp[enters_block_def, inl_active_result_def] >> rpt strip_tac >>
  `s_phi.vs_current_bb = s.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >> metis_tac[finite_step_run_exit, finite_step_run_next]
QED

Theorem inl_active_result_next:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  finite_step C inst s (OK u) /\ ~is_terminator inst.inst_opcode /\
  u.vs_current_bb = s.vs_current_bb /\
  inl_active_result C fn (u with vs_inst_idx := SUC s.vs_inst_idx) r ==>
  inl_active_result C fn s r
Proof
  simp[inl_active_result_def] >> rpt strip_tac >>
  gvs[] >> metis_tac[finite_step_block_next]
QED

Theorem inl_active_result_jump:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  finite_block C bb s (OK u) /\ ~u.vs_halted /\
  enters_block fn u a /\ inl_active_result C fn a r ==>
  inl_active_result C fn s r
Proof
  strip_tac >> simp[inl_active_result_def] >>
  metis_tac[inl_active_result_entry]
QED

Theorem inl_active_result_exit:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  finite_block C bb s r /\ (!u. r <> OK u) ==>
  inl_active_result C fn s r
Proof
  simp[inl_active_result_def] >> metis_tac[]
QED

Theorem inl_active_result_prefix:
  !C fn entry inst s. execution_prefix C fn entry inst s ==>
    ALL_DISTINCT (fn_labels fn) /\ inl_active_result C fn s r ==>
    finite_run C fn entry r
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac
  >- metis_tac[inl_active_result_entry]
  >- (rpt strip_tac >> first_x_assum irule >> simp[] >>
      mp_tac (SPEC_ALL active_inst_block_lookup) >>
      impl_tac >- asm_rewrite_tac [] >> strip_tac >>
      irule inl_active_result_next >>
      qexistsl_tac [`bb`, `inst`, `post`] >>
      drule_all_then strip_assume_tac step_preserves_control_flow >> simp[finite_step_iff] >>
      qexists_tac `fuel` >> simp[]) >>
  rpt strip_tac >> first_x_assum irule >> simp[] >>
  mp_tac (SPEC_ALL active_inst_block_lookup) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  irule inl_active_result_jump >>
  goal_assum (drule_at Any) >> qexistsl_tac [`s''`, `post`] >> simp[] >>
  `finite_step C inst s (OK post)` by (simp[finite_step_iff] >> metis_tac[]) >>
  mp_tac (Q.INST [`i` |-> `inst`] (SPEC_ALL finite_step_block_term)) >> simp[]
QED

Theorem inl_active_result_context:
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  execution_prefix C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) inst s /\
  ALL_DISTINCT (fn_labels fn) /\ inl_active_result C fn s r ==>
  ?fuel. run_context fuel C vs = r
Proof
  strip_tac >> drule_all inl_active_result_prefix >> strip_tac >>
  drule (cj 3 finite_execution_realizable) >> strip_tac >>
  qexists_tac `n` >> simp[run_context_def, run_function_def]
QED

Theorem inl_active_result_invoke_exit:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  finite_run C callee cs r /\
  ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
  inl_active_result C fn s r
Proof
  strip_tac >> irule inl_active_result_exit >> simp[] >>
  irule finite_step_block_exit >> simp[] >>
  irule finite_step_invoke_exit >> metis_tac[]
QED

Definition inl_pending_context_def:
  inl_pending_context vs C fn entry <=>
    !r. finite_run C fn entry r /\
        ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
        ?fuel. run_context fuel C vs = r
End

Theorem inl_pending_context_root:
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl ==>
  inl_pending_context vs C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  simp[inl_pending_context_def] >> rpt strip_tac >>
  drule (cj 3 finite_execution_realizable) >> strip_tac >>
  qexists_tac `n` >> simp[run_context_def, run_function_def]
QED

Theorem inl_pending_context_call:
  inl_pending_context vs C fn entry /\ ALL_DISTINCT (fn_labels fn) /\
  execution_prefix C fn entry inst s /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
  inl_pending_context vs C callee cs
Proof
  simp[inl_pending_context_def] >> rpt strip_tac >>
  drule execution_prefix_active >> strip_tac >>
  drule_all active_inst_block_lookup >> strip_tac >>
  metis_tac[inl_active_result_invoke_exit, inl_active_result_prefix]
QED

Theorem inl_pending_context_finish:
  inl_pending_context vs C fn entry /\ ALL_DISTINCT (fn_labels fn) /\
  execution_prefix C fn entry inst s /\ inl_active_result C fn s r /\
  ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
  ?fuel. run_context fuel C vs = r
Proof
  simp[inl_pending_context_def] >> metis_tac[inl_active_result_prefix]
QED

Theorem inl_finite_context_start:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  ?fn entry q w qe d.
    joint_initial vs C q /\ decorated_run C fn entry r q 0 w qe d
Proof
  strip_tac >> drule_all ld_run_context_entry >> strip_tac >>
  `finite_run C fn s0 r` by
    (qpat_x_assum `run_blocks fuel C fn s0 = r` (SUBST_ALL_TAC o SYM) >>
     irule (cj 3 finite_execution_complete) >>
     Cases_on `run_blocks fuel C fn s0` >> gvs[terminates_def]) >>
  drule finite_run_entry_active >> strip_tac >>
  `p = s1` by gvs[enters_block_def] >>
  qabbrev_tac `q = JointConfig [] [] FEMPTY entry_taint fn inst' s1 [] FEMPTY []
    [OriginInitial s0; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY inst' s1)]` >>
  `joint_initial vs C q` by
    (simp[Abbr`q`] >> metis_tac[joint_initial_entry]) >>
  `ALL_DISTINCT (fn_labels fn) /\ EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions`
    by (fs[inliner_shape_ok_def, EVERY_MEM, wf_function_def] >>
        metis_tac[lookup_function_MEM]) >>
  qpat_assum `finite_run C fn s0 r`
    (mp_tac o MATCH_MP (cj 3 finite_decoration_complete)) >>
  disch_then (qspecl_then [`q`, `0`, `s1`] mp_tac) >>
  simp[Abbr`q`, decoration_entry_def, decoration_at_def] >>
  metis_tac[]
QED

Theorem inl_execution_prefix_after_block:
  (!C i s r. finite_step C i s r ==> T) /\
  (!C bb s r. finite_block C bb s r ==> !fn entry inst dest next post.
    r = OK post /\
    ALL_DISTINCT (fn_labels fn) /\
    execution_prefix C fn entry inst s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    enters_block fn post dest /\ active_inst fn next dest ==>
    execution_prefix C fn entry next dest) /\
  (!C fn s r. finite_run C fn s r ==> T)
Proof
  ho_match_mp_tac finite_step_strongind >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `post.vs_halted` >> gvs[] >>
      `inst = i` by
        (drule execution_prefix_active >> strip_tac >>
         drule_all active_inst_block_lookup >> gvs[]) >>
      fs[finite_step_iff] >> metis_tac[execution_prefix_block,execution_prefix_active]) >>
  rpt strip_tac >> gvs[] >>
  rename1 `finite_step C i s (OK mid)` >>
  `inst = i` by
    (drule execution_prefix_active >> strip_tac >>
     drule_all active_inst_block_lookup >> gvs[]) >>
  drule_all_then strip_assume_tac finite_step_nonterminator_control >>
  `?j. active_inst fn j (mid with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[finite_block_next_active] >>
  first_x_assum irule >> simp[] >>
  irule_at Any execution_prefix_next >>
  fs[finite_step_iff] >> metis_tac[execution_prefix_active]
QED

Theorem inl_enter_return_block:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source_bb /\
  bb_well_formed source_bb /\ i < LENGTH source_bb.bb_instructions /\
  (EL i source_bb.bb_instructions).inst_opcode = INVOKE /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  ~MEM r (fn_labels caller) ==>
  ?tb. lookup_block r fn'.fn_blocks = SOME tb /\
       MAP inline_inst_fields tb.bb_instructions =
         MAP inline_inst_fields (DROP (SUC i) source_bb.bb_instructions) /\
       enters_block fn' (jump_to r t) (jump_to r t)
Proof
  strip_tac >>
  qabbrev_tac `suffix = DROP (SUC i) source_bb.bb_instructions` >>
  `lookup_block r (SND (inline_call_site (inline_prefix ist.is_inline_count)
      r ist.is_next_inst_id caller callee b i)).fn_blocks =
      SOME <|bb_label := r; bb_instructions := suffix|>` by
    (simp[Abbr`suffix`] >> irule inline_call_site_lookup_return >> simp[] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`l` |-> `r`, `ret` |-> `r`, `p` |-> `inline_prefix ist.is_inline_count`,
      `lbl` |-> `source_bb.bb_label`, `bb` |-> `<|bb_label := r; bb_instructions := suffix|>`]
    (SPEC_ALL inline_one_site_lookup_fields)) >>
  impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qpat_x_assum `r = return_block_label _ _` (K ALL_TAC) >>
  `!inst. MEM inst suffix ==> inst.inst_opcode <> PHI` by
    (simp[Abbr`suffix`, GSYM EVERY_MEM, arithmeticTheory.ADD1] >>
     irule inline_invoke_suffix_nonphi >> simp[]) >>
  `MAP (\inst. if inst.inst_opcode <> PHI then inst
               else subst_label_inst source_bb.bb_label r inst) suffix = suffix` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM (CONJUNCT1 MAP_ID)])) >>
     PURE_REWRITE_TAC [MAP_EQ_f] >> simp[]) >>
  `MAP inline_inst_fields tb.bb_instructions = MAP inline_inst_fields suffix` by
    (qpat_x_assum `MAP inline_inst_fields tb.bb_instructions = _` mp_tac >>
     simp[] >>
     Cases_on `MEM r (bb_succs <|bb_label := r; bb_instructions := suffix|>)` >> simp[]) >>
  `phi_prefix_length tb.bb_instructions = 0` by
    (drule inline_fields_phi_prefix >>
     simp[Abbr`suffix`, arithmeticTheory.ADD1] >>
     drule_all inline_invoke_suffix_phi_prefix >> simp[]) >>
  qexists_tac `tb` >> simp[enters_block_def, jump_to_def] >>
  Cases_on `tb.bb_instructions` >> gvs[phi_prefix_length_def, eval_phis_def] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[]
QED

Triviality inl_phi_value:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  eval_operand op f.if_state = SOME x /\
  (!v. op = Var v /\ retpc_var f.if_fn v ==>
       ?y. lookup_var (f.if_var v) t = SOME y) /\
  (!v. op = Var v /\ retpc_var f.if_fn v ==> retpc_var f.if_fn out) ==>
  ?y. eval_operand (case op of Var v => Var (f.if_var v) | _ => op) t = SOME y /\
      (~retpc_var f.if_fn out ==>
       inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
         (op_taint (tn with t_var := f.if_tvar) op) x y)
Proof
  `!w. inl_value_agree sites dyn NONE NONE {} w w` by
    simp[inl_value_agree_def, word_agree_except_def] >>
  Cases_on `op` >> simp[eval_operand_def, op_prov_def, op_taint_def] >>
  rpt strip_tac >> Cases_on `retpc_var f.if_fn s` >>
  gvs[inl_vars_agree_def, op_taint_def] >> metis_tac[]
QED

Theorem inl_eval_caller_phi:
  inl_vars_agree sites dyn f t /\ f.if_var = I /\
  f.if_state.vs_labels = t.vs_labels /\
  f.if_state.vs_prev_bb = SOME prev /\
  t.vs_prev_bb = SOME (if repair /\ prev = old then fresh else prev) /\
  inline_inst_fields target =
    inline_inst_fields (if repair then subst_label_inst old fresh phi else phi) /\
  phi_well_formed phi.inst_operands /\
  EVERY (\op. !l. op = Label l ==> MEM l labels) phi.inst_operands /\
  MEM prev labels /\ ~MEM fresh labels /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var w t = SOME y) /\
  MEM phi (fn_insts f.if_fn) /\ phi.inst_opcode = PHI /\
  eval_one_phi f.if_state phi = SOME (v,x) ==>
  ?y. eval_one_phi t target = SOME (f.if_var v,y) /\
      (~retpc_var f.if_fn v ==>
       inl_value_agree sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ phi)
         (phi_prov f.if_state.vs_prev_bb f.if_prov phi)
         (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) phi) x y)
Proof
  strip_tac >>
  mp_tac (Q.INST [`ops` |-> `phi.inst_operands`]
    (SPEC_ALL inline_resolve_phi_supported_repair)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `target.inst_outputs = phi.inst_outputs /\
   target.inst_operands =
     (if repair then MAP (subst_label_op old fresh) phi.inst_operands
      else phi.inst_operands)` by
    (Cases_on `repair` >> gvs[inline_inst_fields_def, subst_label_inst_def]) >>
  qpat_x_assum `eval_one_phi f.if_state phi = SOME (v,x)` mp_tac >>
  simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `eval_operand op f.if_state = SOME x` >>
  rename1 `phi.inst_outputs = [dest]` >>
  simp[eval_one_phi_def, phi_prov_def, phi_taint_def] >>
  mp_tac (Q.INST [`out` |-> `dest`] (SPEC_ALL inl_phi_value)) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> gvs[eval_operand_def] >>
      metis_tac[guarded_phi_classification, MEM]) >>
  Cases_on `op` >> simp[]
QED

Theorem inl_parallel_phis:
  !instrs tinstrs post.
    inl_R lo D tn sites dyn clone_ids (f::rest) t /\ INJ f.if_var UNIV UNIV /\
    eval_phis f.if_state instrs = OK post /\
    (!inst v g u. MEM inst instrs /\ v IN set inst.inst_outputs /\
      MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
    LIST_REL (\i j. (i.inst_opcode = PHI <=> j.inst_opcode = PHI) /\
      (i.inst_opcode = PHI ==> !v x. eval_one_phi f.if_state i = SOME (v,x) ==>
        ?y. eval_one_phi t j = SOME (f.if_var v,y) /\
          (~retpc_var f.if_fn v ==>
            inl_value_agree sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ i)
              (phi_prov f.if_state.vs_prev_bb f.if_prov i)
              (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) i) x y)))
      instrs tinstrs ==>
    ?target. eval_phis t tinstrs = OK target /\
      inl_R lo D tn sites dyn clone_ids
        ((f with <| if_state := post;
           if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
           if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
           if_tvar := phis_taint f.if_state.vs_prev_bb
             (tn with t_var := f.if_tvar) instrs |>)::rest) target
Proof
  Induct >> Cases_on `tinstrs` >> simp[eval_phis_def, phis_prov_def, phis_taint_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `sphi.inst_opcode = PHI <=> tphi.inst_opcode = PHI` >>
  Cases_on `sphi.inst_opcode = PHI` >> gvs[AllCaseEqs()] >>
  rename1 `eval_one_phi f.if_state sphi = SOME (dest,value)` >>
  `sphi.inst_outputs = [dest]` by fs[eval_one_phi_def, AllCaseEqs()] >>
  qpat_x_assum `!tt. _ ==> ?target. _` (qspec_then `t'` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `target` strip_assume_tac) >>
  qexists_tac `update_var (f.if_var dest) y target` >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `inl_R _ _ _ _ _ _ (next::rest) _` >>
  qabbrev_tac `mid = f with <|if_state := s'';
    if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
    if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
    if_tvar := phis_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) instrs|>` >>
  mp_tac (Q.INST [`f` |-> `mid`, `f'` |-> `next`, `t` |-> `target`,
    `v` |-> `dest`, `x` |-> `value`, `fs` |-> `rest`] (SPEC_ALL inl_R_write)) >>
  impl_tac
  >- (simp[Abbr`next`, Abbr`mid`, INJ_DEF, set_prov_def, set_var_taint_def,
        FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def, AllCaseEqs()] >>
      Cases_on `phi_prov f.if_state.vs_prev_bb f.if_occ sphi` >>
      Cases_on `phi_prov f.if_state.vs_prev_bb f.if_prov sphi` >>
      gvs[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, INJ_DEF] >> metis_tac[]) >>
  simp[Abbr`mid`]
QED

Theorem inl_caller_phis:
  inl_R lo D tn sites dyn clone_ids [f] t /\ f.if_var = I /\
  f.if_state.vs_prev_bb = SOME prev /\
  t.vs_prev_bb = SOME (if repair /\ prev = old then fresh else prev) /\
  MEM prev labels /\ ~MEM fresh labels /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var w t = SOME y) /\
  eval_phis f.if_state instrs = OK post /\
  EVERY (\i. MEM i (fn_insts f.if_fn) /\
    (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l labels) i.inst_operands)) instrs /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tinstrs) tinstrs) =
  MAP (\i. inline_inst_fields (if repair then subst_label_inst old fresh i else i))
    (TAKE (phi_prefix_length instrs) instrs) ==>
  ?target. eval_phis t tinstrs = OK target /\
    inl_R lo D tn sites dyn clone_ids
      [f with <| if_state := post;
         if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
         if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
         if_tvar := phis_taint f.if_state.vs_prev_bb
           (tn with t_var := f.if_tvar) instrs |>] target
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  qabbrev_tac `phis = TAKE (phi_prefix_length instrs) instrs` >>
  qabbrev_tac `tphis = TAKE (phi_prefix_length tinstrs) tinstrs` >>
  qpat_x_assum `MAP _ tphis = MAP _ phis` mp_tac >>
  simp[LIST_EQ_REWRITE, EL_MAP] >> strip_tac >>
  qpat_x_assum `eval_phis f.if_state instrs = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix, phis_prov_prefix, phis_taint_prefix] >>
  EVERY_ASSUM (fn th => if can (match_term ``Abbrev (_ = _)``) (concl th) then
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] else ALL_TAC) >>
  strip_tac >>
  mp_tac (Q.SPECL [`phis`, `tphis`, `post`]
    (Q.INST [`rest` |-> `[]`] inl_parallel_phis)) >>
  simp[INJ_DEF, LIST_REL_EL_EQN] >> disch_then irule >>
  gen_tac >> strip_tac >>
  rename1 `k < LENGTH phis` >>
  `MEM (EL k phis) instrs` by (simp[Abbr`phis`] >> metis_tac[EL_MEM, MEM_TAKE]) >>
  `inline_inst_fields (EL k tphis) =
    inline_inst_fields (if repair then subst_label_inst old fresh (EL k phis) else EL k phis)`
    by (first_x_assum (qspec_then `k` mp_tac) >> simp[EL_MAP]) >>
  `(EL k tphis).inst_opcode = (EL k phis).inst_opcode` by
    (qpat_x_assum `inline_inst_fields (EL k tphis) = _` mp_tac >>
     Cases_on `repair` >> simp_tac (srw_ss()) [inline_inst_fields_def, subst_label_inst_def]) >>
  simp[] >> rpt strip_tac >>
  mp_tac (Q.INST [`target` |-> `EL k tphis`, `phi` |-> `EL k phis`]
    (SPEC_ALL inl_eval_caller_phi)) >>
  impl_tac >- (asm_rewrite_tac[] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_read_memory:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  (!j. j < z ==> inl_memory_demand sites dyn lo mask (p+j) (q+j)) ==>
  read_memory p z s = read_memory q z t
Proof
  strip_tac >>
  irule read_memory_eq_from_bytes >> rpt strip_tac >>
  fs[inl_site_memory_demand, demand_agree_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_revert_step:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  i.inst_opcode = REVERT /\ i.inst_operands = [p_op;z_op] /\
  j.inst_opcode = REVERT /\ j.inst_operands = [q_op;z_op'] /\
  eval_operand p_op s = SOME p /\ eval_operand q_op t = SOME q /\
  eval_operand z_op s = SOME z /\ eval_operand z_op' t = SOME z /\
  (!k. k < w2n z ==>
     inl_memory_demand sites dyn lo mask (w2n p+k) (w2n q+k)) ==>
  ?s' t'. step_inst_base i s = Abort Revert_abort s' /\
           step_inst_base j t = Abort Revert_abort t' /\
           dead_result_rel D (Abort Revert_abort s') (Abort Revert_abort t') /\
           s'.vs_returndata = t'.vs_returndata
Proof
  strip_tac >>
  `read_memory (w2n p) (w2n z) s = read_memory (w2n q) (w2n z) t` by
    (irule inl_read_memory >> metis_tac[]) >>
  qexistsl_tac [`revert_state (set_returndata (read_memory (w2n p) (w2n z) s) s)`,
                `revert_state (set_returndata (read_memory (w2n q) (w2n z) t) t)`] >>
  conj_tac >- fs[step_inst_base_opcode_eqs, read_memory_def] >>
  conj_tac >- fs[step_inst_base_opcode_eqs, read_memory_def] >>
  simp[dead_result_rel_def, revert_state_def, set_returndata_def]
QED

Theorem inl_revert_forward_suffix:
  rfp_cut_safe_at fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\
  (s.vs_inst_idx = i \/ s.vs_inst_idx = j) /\ n <= i ==>
  revert_forward_pair
    (bb with bb_instructions := DROP n bb.bb_instructions) (i-n) (j-n)
Proof
  strip_tac >>
  `revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions)
    0 (j-i)` by metis_tac[rfp_cut_safe_at_def] >>
  `i < LENGTH bb.bb_instructions /\ i < j` by
    (qpat_assum `revert_forward_pair bb i j`
       (mp_tac o MATCH_MP revert_forward_pair_split) >>
     strip_tac >> simp[] >> decide_tac) >>
  qabbrev_tac `pre = TAKE (i-n) (DROP n bb.bb_instructions)` >>
  `LENGTH pre = i-n` by
    (simp[Abbr`pre`, LENGTH_TAKE_EQ] >> decide_tac) >>
  `pre ++ DROP i bb.bb_instructions = DROP n bb.bb_instructions` by
    (`DROP (i-n) (DROP n bb.bb_instructions) = DROP i bb.bb_instructions` by
       (simp[DROP_DROP_T] >> `i-n+n = i` by decide_tac >> simp[]) >>
     metis_tac[TAKE_DROP]) >>
  qpat_assum `revert_forward_pair (_ with bb_instructions := DROP i _) 0 _`
    (mp_tac o MATCH_MP (Q.SPEC `pre` scfg_revert_forward_pair_prefix)) >>
  `i-n + (j-i) = j-n` by decide_tac >>
  simp[]
QED

Theorem inl_revert_forward_payload:
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME ti /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [d;src;n] /\
  ti.inst_opcode = RETURNDATACOPY /\ ti.inst_operands = [td;tsrc;tn] /\
  DROP (SUC s.vs_inst_idx) bb.bb_instructions = mid ++ rev::tail /\
  DROP (SUC t.vs_inst_idx) tb.bb_instructions = tmid ++ trev::ttail /\
  EVERY (\x. x.inst_opcode = ASSIGN) mid /\
  EVERY (\x. x.inst_opcode = ASSIGN) tmid /\
  rev.inst_opcode = REVERT /\ rev.inst_operands = [p;z] /\
  trev.inst_opcode = REVERT /\ trev.inst_operands = [tp;tz] /\
  eval_operand d s = eval_operand (resolve_block_assigns (REVERSE mid) p) s /\
  eval_operand n s = eval_operand (resolve_block_assigns (REVERSE mid) z) s /\
  eval_operand td t = eval_operand (resolve_block_assigns (REVERSE tmid) tp) t /\
  eval_operand tn t = eval_operand (resolve_block_assigns (REVERSE tmid) tz) t /\
  eval_operand src s = eval_operand tsrc t /\
  eval_operand n s = eval_operand tn t /\ s.vs_returndata = t.vs_returndata /\
  exec_block fuel C bb s = Abort Revert_abort u /\
  exec_block tfuel C' tb t = Abort Revert_abort v ==>
  u.vs_returndata = v.vs_returndata
Proof
  strip_tac >>
  mp_tac (Q.INST [`k` |-> `fuel`, `dst` |-> `d`, `sz` |-> `n`,
      `ptr_op` |-> `p`, `len` |-> `z`, `se` |-> `u`]
    (SPEC_ALL exec_block_returndatacopy_assign_revert)) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `tfuel`, `C` |-> `C'`, `bb` |-> `tb`, `s` |-> `t`,
      `i` |-> `ti`, `dst` |-> `td`, `src` |-> `tsrc`, `sz` |-> `tn`,
      `mid` |-> `tmid`, `rev` |-> `trev`, `tail` |-> `ttail`,
      `ptr_op` |-> `tp`, `len` |-> `tz`, `se` |-> `v`]
    (SPEC_ALL exec_block_returndatacopy_assign_revert)) >>
  simp[] >> strip_tac >> gvs[]
QED
