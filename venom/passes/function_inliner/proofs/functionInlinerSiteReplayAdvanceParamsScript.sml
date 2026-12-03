Theory functionInlinerSiteReplayAdvanceParams
Ancestors
  callLayoutDefs functionInlinerDefs functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReachParamRoute lowerDloadPtrRawReachable
  unitShapeDefs functionInlinerSiteRel o1LowerDloadOccurrence ptrDiscipline codegenRel
  functionInlinerSiteReplayAdvanceCallOrigin functionInlinerSiteReplayReturnFrames
  functionInlinerContract functionInlinerSiteInv ctxLookupAgreeHelpers
  lowerDloadSourceInterface o1PassContract contextCodegenRel allocaFrontierBound fnEntryStep
  unitTransformDefs
  venomWf venomInst venomExecSemantics venomExecProofs venomState words finite_map list rich_list arithmetic

Theorem inl_advance_clone_param_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f (g::gs) a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ is_param_opcode i.inst_opcode /\
  canonical_param_prefix f.if_fn /\
  get_instruction site.site_block site.site_index = SOME call /\
  LENGTH (get_params (fn_entry_insts f.if_fn)) <= LENGTH (rotate_invoke_ops call.inst_operands) ==>
  i.inst_operands = [Lit (n2w f.if_state.vs_inst_idx)] /\ (?v. i.inst_outputs = [v]) /\
  a.ia_inst.inst_opcode = ASSIGN /\
  a.ia_inst.inst_operands = [EL f.if_state.vs_inst_idx (rotate_invoke_ops call.inst_operands)] /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function f.if_fn` by fs[inl_site_layout_def, inl_site_frame_position_def, LET_THM] >>
  drule_all inl_site_position_wf >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb f.if_fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all inl_reach_param_source_fetch >> strip_tac >>
  `bb.bb_label = f.if_state.vs_current_bb` by metis_tac[lookup_block_label] >>
  `bb_well_formed bb /\ MEM f.if_state.vs_current_bb (fn_labels f.if_fn)` by
    (fs[wf_function_def, fn_labels_def, MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `f.if_state.vs_inst_idx < LENGTH (rotate_invoke_ops call.inst_operands)` by decide_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  qpat_x_assum `inl_site_frame_position _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_frame_position_def, inl_clone_pc_def]) >>
  `call.inst_opcode = INVOKE /\ site.site_index < LENGTH site.site_block.bb_instructions /\
   EL site.site_index site.site_block.bb_instructions = call` by
    (conj_tac >- metis_tac[optionTheory.SOME_11] >> fs[get_instruction_def, AllCaseEqs()]) >>
  `~MEM (STRCAT site.site_prefix f.if_state.vs_current_bb) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix f.if_state.vs_current_bb <> site.site_return` by metis_tac[] >>
  `?tb j. lookup_block (STRCAT site.site_prefix f.if_state.vs_current_bb) site.site_target.fn_blocks = SOME tb /\
    get_instruction tb f.if_state.vs_inst_idx = SOME j /\ j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL f.if_state.vs_inst_idx (rotate_invoke_ops call.inst_operands)] /\
    j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (irule inl_site_clone_param >> simp[] >>
     map_every qexists_tac [`b`, `site.site_callee`, `site.site_caller`, `bb`,
       `site.site_index`, `ist`, `ist'`, `id`, `site.site_block`] >>
     qpat_assum `site.site_prefix = _` (rewrite_tac o single o SYM) >>
     qpat_assum `site.site_return = _` (rewrite_tac o single o SYM) >>
     metis_tac[]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `j = a.ia_inst` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  gvs[]
QED

Theorem inl_advance_retained_param_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  is_param_opcode i.inst_opcode ==>
  a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  drule_all inl_site_position_wf >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by
    (qpat_x_assum `is_param_opcode _` mp_tac >> Cases_on `i.inst_opcode` >> simp[is_param_opcode_def]) >>
  `?bb. lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
        get_instruction bb f.if_state.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup] >>
  `?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
        get_instruction tb a.ia_state.vs_inst_idx = SOME a.ia_inst` by
    metis_tac[active_inst_block_lookup] >>
  Cases_on `f.if_fn = site.site_caller` >- (
    `~(f.if_state.vs_current_bb = site.site_block.bb_label /\
       f.if_state.vs_inst_idx = site.site_index)` by
      (strip_tac >> fs[inl_site_layout_def, LET_THM] >> metis_tac[optionTheory.SOME_11]) >>
    `(f.if_state.vs_current_bb = site.site_block.bb_label ==> f.if_state.vs_inst_idx <> site.site_index)` by
      metis_tac[] >>
    `lookup_block f.if_state.vs_current_bb site.site_caller.fn_blocks = SOME bb` by (simp[] >> (bossLib.gvs [])) >>
    drule_all inl_site_layout_caller_inst >> simp[LET_THM] >> strip_tac >>
    fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
    metis_tac[optionTheory.SOME_11]) >>
  fs[inl_site_frame_position_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem inl_advance_retained_param_effect:
  inl_R lo D tn sites dyn clone_ids [f] t /\ f.if_tvar = tn.t_var /\
  f.if_var = I /\ inst_wf i /\ MEM i (fn_insts f.if_fn) /\
  (i.inst_opcode = PARAM \/ i.inst_opcode = RETPC_PARAM) /\
  inl_param_values sites dyn HP PG f.if_state.vs_params t.vs_params /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f [] HP PG i
     (OK post) (step_inst_base i t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?k v. i.inst_operands = [Lit k] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `i.inst_opcode = PARAM \/ _` mp_tac >>
     strip_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `inl_effect_outputs f [] i i` by simp[inl_effect_outputs_def, pred_setTheory.INJ_DEF] >>
  `(i.inst_opcode = PARAM /\ inl_param_values sites dyn HP PG f.if_state.vs_params t.vs_params \/
    i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v)` by
    metis_tac[retpc_var_def, copy_phi_var_seed, MEM] >>
  metis_tac[inl_retained_param_step]
QED

(* In a cloned activation the target instruction is a single assignment.
   Its argument comes from the saved caller; the updated source relation is
   the same one as for retained PARAM, including for the opaque return PC. *)
Theorem inl_advance_clone_param_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\
  i.inst_operands = [Lit idx] /\ i.inst_outputs = [v] /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\ eval_operand op t = SOME y /\
  (i.inst_opcode = PARAM /\ w2n idx < LENGTH f.if_state.vs_params /\
   inl_value_agree sites dyn
     (if w2n idx < LENGTH HP then EL (w2n idx) HP else NONE)
     (if w2n idx < LENGTH PG then EL (w2n idx) PG else NONE)
     {} (EL (w2n idx) f.if_state.vs_params) y \/
   i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
     (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `step_inst_base j t = OK (update_var (f.if_var v) y t)` by
    simp[step_inst_base_opcode_eqs] >>
  qabbrev_tac `x = if i.inst_opcode = PARAM then EL (w2n idx) f.if_state.vs_params
                   else f.if_state.vs_return_pc_token` >>
  `post = update_var v x f.if_state /\
   source_memory_write_ranges i f.if_state = [] /\
   ~MEM i.inst_opcode [MSTORE; ISTORE; MCOPY; SSTORE; TSTORE] /\
   (~retpc_var f.if_fn v ==> inl_value_agree sites dyn
       (occurrence_out f.if_owner HP f.if_occ i post) (out_prov PG f.if_prov i post)
       (out_taint tn i f.if_state) x y)` by
    (qpat_x_assum `(i.inst_opcode = PARAM /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     gvs[Abbr `x`, step_inst_base_opcode_eqs, source_memory_write_ranges_def,
         occurrence_out_def, out_prov_def, out_taint_def, eval_operand_def]) >>
  fs[inl_effect_outputs_def] >>
  mp_tac (Q.INST [`s'` |-> `post`] (SPEC_ALL inl_R_write_result)) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
  simp[inl_effect_result_def, LET_THM]
QED

Triviality inl_advance_saved_param_value:
  frame_reachable vs C (cf::cs) PG G tn fn i s /\ ptr_discipline lo C vs /\
  inl_saved_frame g cf u /\ inl_vars_agree sites dyn g t /\
  g.if_var = I /\ t.vs_labels = s.vs_labels /\ opaque_use_ok cf.cf_fn /\
  cf.cf_inst.inst_opcode = INVOKE /\ cf.cf_inst.inst_operands = Label nm::ops /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ MEM op ops /\
  eval_operand op cf.cf_state = SOME x ==>
  ?y. eval_operand op t = SOME y /\
      inl_value_agree sites dyn (op_prov u.of_prov op) (op_prov cf.cf_prov op) {} x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?old. frame_reachable vs C cs cf.cf_params cf.cf_prov old cf.cf_fn cf.cf_inst cf.cf_state /\
         old.t_var = cf.cf_tvar` by
    (drule inl_advance_saved_call_reachable >> disch_then (qspecl_then [`[]`, `cf`, `cs`] mp_tac) >> simp[]) >>
  `g.if_state.vs_labels = t.vs_labels` by
    (qpat_assum `frame_reachable vs C (cf::cs) PG G tn fn i s`
       (mp_tac o MATCH_MP inl_replay_reachable_env) >>
     fs[inl_saved_frame_def, inl_replay_env_def]) >>
  `eval_operand op g.if_state = SOME x` by fs[inl_saved_frame_def] >>
  `!v. op = Var v ==> ~retpc_var g.if_fn v` by
    (rpt strip_tac >> `MEM cf.cf_inst (fn_insts cf.cf_fn)` by
       metis_tac[active_inst_mem_fn_insts] >>
     `MEM (Var v) cf.cf_inst.inst_operands /\ retpc_var cf.cf_fn v` by gvs[inl_saved_frame_def] >>
     drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  `taint_ok cf.cf_fn old cf.cf_inst cf.cf_state` by
    (qpat_x_assum `ptr_discipline _ _ _` (strip_assume_tac o REWRITE_RULE [ptr_discipline_def]) >>
     qpat_x_assum `!stk PG G tn fn inst s. _` (drule_then (fn th => metis_tac[th]))) >>
  `op_taint old op = {}` by metis_tac[taint_ok_invoke_operand, MEM] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `old` mp_tac) >>
  Cases_on `op` >> gvs[inl_saved_frame_def, op_taint_def]
QED

Triviality inl_advance_eval_arg_position:
  !ops s args. eval_operands ops s = SOME args ==>
  LENGTH args = LENGTH ops /\
  !k. k < LENGTH ops ==> eval_operand (EL k ops) s = SOME (EL k args)
Proof
  Induct >> simp[eval_operands_def] >> rpt gen_tac >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >> simp[] >>
  gen_tac >> Cases_on `k` >> simp[]
QED

Triviality inl_advance_site_saved_call:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f (g::gs) a /\
  inl_saved_frame g cf u /\ active_inst cf.cf_fn cf.cf_inst cf.cf_state ==>
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  MEM cf.cf_inst (fn_insts site.site_caller) /\
  ?ops. cf.cf_inst.inst_opcode = INVOKE /\
        cf.cf_inst.inst_operands = Label f.if_fn.fn_name::ops
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_caller` by fs[inl_site_layout_def, LET_THM] >>
  `ALL_DISTINCT (fn_labels cf.cf_fn)` by
    gvs[inl_site_frame_position_def, inl_saved_frame_def, wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  drule active_inst_mem_fn_insts >>
  fs[inl_site_frame_position_def, inl_site_layout_def, inl_saved_frame_def, LET_THM] >>
  metis_tac[optionTheory.SOME_11]
QED

Triviality inl_advance_selected_param:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  inl_site_frame_position site f (g::gs) a /\ inl_at_activation vs C' a /\
  inl_saved_frame g cf u /\ active_inst cf.cf_fn cf.cf_inst cf.cf_state /\
  active_inst f.if_fn i f.if_state /\ is_param_opcode i.inst_opcode /\
  (i.inst_opcode = PARAM \/ i.inst_opcode = RETPC_PARAM) /\
  decode_invoke cf.cf_inst = SOME (nm,ops) ==>
  opaque_use_ok cf.cf_fn /\
  i.inst_operands = [Lit (n2w f.if_state.vs_inst_idx)] /\
  w2n (n2w f.if_state.vs_inst_idx :256 word) = f.if_state.vs_inst_idx /\
  (?v. i.inst_outputs = [v]) /\
  a.ia_inst.inst_opcode = ASSIGN /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (i.inst_opcode = PARAM /\ f.if_state.vs_inst_idx < LENGTH ops /\
   a.ia_inst.inst_operands = [EL f.if_state.vs_inst_idx ops] \/
   i.inst_opcode = RETPC_PARAM /\ a.ia_inst.inst_operands = [Lit 0w])
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_site_saved_call >> strip_tac >>
  `f.if_fn = site.site_callee /\ cf.cf_fn = site.site_caller` by
    gvs[inl_site_frame_position_def, inl_saved_frame_def] >>
  `MEM f.if_fn (reachable_ctx C).ctx_functions /\ MEM cf.cf_fn (reachable_ctx C).ctx_functions /\
   wf_function f.if_fn` by gvs[inl_site_layout_def, LET_THM] >>
  `cf.cf_inst.inst_operands = Label f.if_fn.fn_name::ops` by
    fs[decode_invoke_def] >>
  `canonical_param_prefix f.if_fn /\ opaque_use_ok cf.cf_fn /\
   IS_SOME (fn_retpc_param f.if_fn) /\
   LENGTH (get_params (fn_entry_insts f.if_fn)) = SUC (LENGTH ops) /\
   LENGTH (fn_entry_insts f.if_fn) < dimword (:256)` by
    (qpat_x_assum `inliner_site_inv _ _ _ _` mp_tac >>
     simp[inliner_site_inv_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     strip_tac >> rpt conj_tac >>
     TRY (first_x_assum (qspecl_then [`cf.cf_fn`, `cf.cf_inst`, `f.if_fn`, `ops`] mp_tac) >>
          simp[rotate_invoke_ops_def, ADD1] >> NO_TAC) >> metis_tac[]) >>
  `LENGTH (get_params (fn_entry_insts f.if_fn)) <=
   LENGTH (rotate_invoke_ops cf.cf_inst.inst_operands)` by simp[rotate_invoke_ops_def, ADD1] >>
  drule_all inl_advance_clone_param_code >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  drule_all inl_reach_param_source_fetch >> strip_tac >>
  `f.if_state.vs_inst_idx < dimword (:256)` by metis_tac[get_params_el, LESS_TRANS] >>
  simp[w2n_n2w] >>
  qpat_x_assum `i.inst_opcode = PARAM \/ _` (DISJ_CASES_THEN assume_tac) >>
  gvs[rotate_invoke_ops_def, EL_APPEND_EQN] >>
  rename1 `decode_invoke _ = SOME (_,args)` >>
  `f.if_state.vs_inst_idx < LENGTH args \/ f.if_state.vs_inst_idx = LENGTH args` by decide_tac >>
  fs[] >> TRY decide_tac
QED

Triviality inl_advance_cloned_param_certificate:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ptr_discipline lo C vs /\
  inl_site_frame_position site f [g] a /\ inl_at_activation vs C' a /\
  inl_saved_frame g cf u /\
  occ_frame_reachable vs C (cf::cs) PG G tn f.if_fn i f.if_state n owner (u::us) B HP H /\
  active_inst f.if_fn i f.if_state /\ is_param_opcode i.inst_opcode /\
  (i.inst_opcode = PARAM \/ i.inst_opcode = RETPC_PARAM) /\
  inl_R lo D tn sites dyn clone_ids [f;g] a.ia_state /\ f.if_tvar = tn.t_var /\
  INJ f.if_var UNIV UNIV /\
  (!v w. w IN FDOM g.if_state.vs_vars ==> g.if_var w <> f.if_var v) /\
  step_inst_base i f.if_state = OK post ==>
  a.ia_inst.inst_opcode = ASSIGN /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn clone_ids f [g] HP PG i
    (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule inl_advance_occ_call_origin >> simp[inl_advance_call_origin_def] >> strip_tac >>
  drule_all inl_advance_selected_param >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (butlast (CONJUNCTS th)) >>
                       assume_tac (List.last (CONJUNCTS th))) >>
  `inl_effect_outputs f [g] i a.ia_inst` by simp[inl_effect_outputs_def] >>
  `inl_vars_agree sites dyn g a.ia_state /\ a.ia_state.vs_labels = f.if_state.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  `g.if_var = I` by fs[inl_site_frame_position_def] >>
  `cf.cf_inst.inst_operands = Label nm::ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `inst_wf a.ia_inst` by
    (qpat_assum `(i.inst_opcode = PARAM /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     simp[inst_wf_def]) >>
  simp[] >>
  qpat_x_assum `(i.inst_opcode = PARAM /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac)
  >- (drule inl_advance_eval_arg_position >> strip_tac >>
      `MEM (EL f.if_state.vs_inst_idx ops) ops /\
       eval_operand (EL f.if_state.vs_inst_idx ops) cf.cf_state =
         SOME (EL f.if_state.vs_inst_idx f.if_state.vs_params)` by simp[EL_MEM] >>
      drule_all inl_advance_saved_param_value >> strip_tac >>
      mp_tac (Q.INST [`idx` |-> `n2w f.if_state.vs_inst_idx`,
        `j` |-> `a.ia_inst`, `op` |-> `EL f.if_state.vs_inst_idx ops`, `t` |-> `a.ia_state`,
        `rest` |-> `[g]`] (SPEC_ALL inl_advance_clone_param_effect)) >>
      simp[EL_MAP, inl_effect_outputs_def]) >>
  `retpc_var f.if_fn v` by
    (simp[retpc_var_def] >> irule copy_phi_var_seed >> qexists_tac `i` >>
     simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  mp_tac (Q.INST [`idx` |-> `n2w f.if_state.vs_inst_idx`,
    `j` |-> `a.ia_inst`, `op` |-> `Lit 0w`, `t` |-> `a.ia_state`, `rest` |-> `[g]`,
    `y` |-> `0w`] (SPEC_ALL inl_advance_clone_param_effect)) >>
  simp[eval_operand_def, inl_effect_outputs_def]
QED

Triviality inl_advance_param_opcodes:
  is_param_opcode opc /\ opc <> FMP_PARAM ==> opc = PARAM \/ opc = RETPC_PARAM
Proof
  Cases_on `opc` >> simp[is_param_opcode_def]
QED

Theorem inl_advance_param_certificate:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a ss sites dyn /\
  active_inst fn i s /\ is_param_opcode i.inst_opcode /\ step_inst_base i s = OK post ==>
  ~MEM i.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET] /\
  ~MEM a.ia_inst.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET; INVOKE] /\
  ~is_terminator a.ia_inst.inst_opcode /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f rest HP PG i
    (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by
    (rpt gen_tac >> disch_tac >> irule inl_site_replay_disjoint >> metis_tac[]) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[occ_frame_reachable_annotation] >>
  `i.inst_opcode <> FMP_PARAM` by
    (drule active_inst_mem_fn_insts >> strip_tac >> drule_all ld_ctx_ptr_excluded_opcodes >> simp[]) >>
  drule_all inl_advance_param_opcodes >> disch_then assume_tac >>
  `~MEM i.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET]` by
    (qpat_x_assum `i.inst_opcode = PARAM \/ _` (DISJ_CASES_THEN assume_tac) >> simp[]) >>
  simp[] >> Cases_on `rest`
  >- (`a.ia_inst = i` by (irule inl_advance_retained_param_code >> metis_tac[]) >>
      `f.if_var = I` by fs[inl_site_frame_position_def] >>
      `MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
      `inl_param_values sites dyn HP PG f.if_state.vs_params a.ia_state.vs_params` by gvs[] >>
      `step_inst_base i f.if_state = OK post` by simp[] >>
      drule_all inl_advance_retained_param_effect >> strip_tac >>
      qpat_x_assum `i.inst_opcode = PARAM \/ _` (DISJ_CASES_THEN assume_tac) >>
      simp[is_terminator_def, MAP_ID]) >>
  rename1 `inl_site_frame_position _ _ (g::gs) _` >>
  `gs = []` by fs[inl_site_frame_position_def] >>
  `INJ f.if_var UNIV UNIV` by metis_tac[inl_site_position_wf] >>
  gvs[] >>
  `a.ia_inst.inst_opcode = ASSIGN /\ inst_wf a.ia_inst /\
   a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
   inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f [g] HP PG i
      (OK post) (step_inst_base a.ia_inst a.ia_state)` by
    (irule inl_advance_cloned_param_certificate >> simp[is_param_opcode_def] >> metis_tac[]) >>
  simp[is_terminator_def]
QED
