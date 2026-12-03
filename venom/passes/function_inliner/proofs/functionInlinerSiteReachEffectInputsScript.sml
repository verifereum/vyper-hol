Theory functionInlinerSiteReachEffectInputs
Ancestors
  functionInlinerSiteReachEffects functionInlinerSiteReachOperands functionInlinerSiteReachSync
  contextCodegenRel
  functionInlinerSiteFitVarSupport functionInlinerSiteFitDynamic functionInlinerSiteFitStatic
  lowerDloadExternalInputs lowerDloadSafetyValues o1LowerDloadJointScalar
  simplifyCfgAvailability o1ContractSimplifyCfgSrcFrame frameRawProjection
  functionInlinerSiteInv functionInlinerSiteGuard functionInlinerSiteRun
  functionInlinerContract o1PassContract ctxLookupAgree ctxLookupAgreeHelpers
  functionInlinerSiteStep functionInlinerSiteRel o1LowerDloadOccurrence
  contextRawReachable contextCodegenRelProps lowerDloadPtrRawReachable memSafeRun
  o1LowerDloadJointRelation ptrDiscipline unitShapeDefs unitTransformDefs pointerConfinedDefs
  memLocDefs
  venomExecSemantics venomExecProofs venomState venomWf venomInst
  finite_map list pred_set arithmetic words option pair

Theorem aligned_effect_source[local]:
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\ i.inst_opcode <> PHI ==>
  wf_function fn /\ inst_wf i /\ opaque_use_ok fn /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s))
Proof
  strip_tac >>
  `inliner_shape_ok C /\ ?nm fn. C.ctx_entry = SOME nm /\
     lookup_function nm C.ctx_functions = SOME fn` by
    (fs[inliner_guarded_site_inv_def] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions /\ ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  `raw_reachable vs C fn i s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  `MEM fn (reachable_ctx C).ctx_functions` by metis_tac[inl_fit_raw_reachable_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\ opaque_use_ok fn` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `inst_wf i` by
    (drule raw_reachable_members >>
     fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  simp[] >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i s` by
    (irule scfg_frame_reachable_entry_root >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  metis_tac[scfg_frame_operand_defined]
QED

Theorem aligned_effect_outputs[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  MEM s.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `~MEM s.rc_inst.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
   ~is_param_opcode s.rc_inst.inst_opcode` by
    (qpat_x_assum `MEM _ _` mp_tac >> simp[MEM] >> strip_tac >> simp[is_param_opcode_def]) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def]) >>
  drule_at (Pat `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`) inl_fit_boundary_value_inst >>
  disch_then (qspecl_then [`ist'`, `ist`, `id`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all inl_fit_distinct_local_names >>
  simp[inl_effect_outputs_def]
QED

Theorem aligned_effect_not_forward[local]:
  wf_function fn /\ active_inst fn i s /\
  MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  ~in_revert_forward fn s
Proof
  strip_tac >> `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  simp[in_revert_forward_def] >> rpt strip_tac >> gvs[] >>
  drule_all revert_forward_at_opcode >> gvs[MEM]
QED

Theorem aligned_effect_qualify[local]:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM t.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ inst_wf s.rc_inst /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  !op. MEM op s.rc_inst.inst_operands ==>
    op_taint s.rc_taint op = {} /\
    (!v. op = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v) /\
    ((FILTER ($= op) s.rc_inst.inst_operands = [op] ==>
      !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
           io.iao_ofst <> op) ==>
     eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all inl_reach_aligned_operands >> simp[LET_THM] >> strip_tac >>
  `s.rc_inst.inst_opcode = t.rc_inst.inst_opcode` by fs[] >>
  `MEM s.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by fs[] >>
  `inl_map_operand w.rw_frame.if_var =
   (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op)` by
    (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
  `t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands` by fs[] >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
   taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    metis_tac[inliner_guarded_access_def] >>
  `s.rc_inst.inst_opcode <> PHI` by fs[] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all aligned_effect_source >> strip_tac >>
  `~in_revert_forward s.rc_fn s.rc_state` by (drule_all aligned_effect_not_forward >> simp[]) >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `(!v. ~retpc_use_ok s.rc_inst v) /\ ~is_pointer_preserving_op s.rc_inst.inst_opcode /\
   ~MEM s.rc_inst.inst_opcode [INVOKE;LT;GT;EQ] /\
   ~MEM s.rc_inst.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    fs[is_pointer_preserving_op_def, retpc_use_ok_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `op_taint s.rc_taint op = {}` by (drule_all ld_numeric_operand_untainted >> simp[]) >>
  `!v. op = Var v ==> ~retpc_var s.rc_fn v` by metis_tac[ld_active_operand_non_retpc] >>
  `!v. op = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v` by metis_tac[] >>
  simp[] >> disch_tac >>
  `op_prov s.rc_prov op = NONE` by
    (drule inl_scalar_operand_provenance >>
     disch_then (qspec_then `op` mp_tac) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `_ ==> t.rc_inst.inst_operands = _ /\ _` mp_tac >>
  simp[] >> (impl_tac >- fs[]) >>
  disch_then (qspec_then `op` mp_tac) >> simp[]
QED

(* Even when an extent is empty, the opcode still evaluates its offset. *)
Theorem aligned_effect_address[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  (!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v) /\
  op_taint s.rc_taint a = {} /\
  eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
  ?x. eval_operand a s.rc_state = SOME x /\
      inl_value_agree w.rw_sites w.rw_dyn
        (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_vars_agree w.rw_sites w.rw_dyn w.rw_frame t.rc_state /\
   w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_fn = s.rc_fn /\
   w.rw_frame.if_occ = w.rw_occ /\ w.rw_frame.if_prov = s.rc_prov /\
   w.rw_frame.if_tvar = s.rc_taint.t_var /\ s.rc_state.vs_labels = t.rc_state.vs_labels` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_R_def, LET_THM] >>
  `?x. eval_operand a s.rc_state = SOME x` by
    (Cases_on `a` >> gvs[eval_operand_def, inl_map_operand_def, IS_SOME_EXISTS]) >>
  `eval_operand a w.rw_frame.if_state = SOME x /\
   w.rw_frame.if_state.vs_labels = t.rc_state.vs_labels /\
   (!v. a = Var v ==> ~retpc_var w.rw_frame.if_fn v)` by simp[] >>
  `(s.rc_taint with t_var := w.rw_frame.if_tvar) = s.rc_taint` by
    simp[taint_component_equality] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `s.rc_taint` mp_tac) >>
  Cases_on `a` >> gvs[inl_map_operand_def]
QED

Theorem aligned_effect_bytes[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y /\
  (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
  io.iao_ofst = a /\
  MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    s.rc_inst s.rc_state) ==>
  !k mask. k < len /\ w2n x + k NOTIN mask ==>
    inl_memory_demand w.rw_sites w.rw_dyn lo mask (w2n x+k) (w2n y+k)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `!b c z. FLOOKUP w.rw_dyn (b,z) = SOME c ==>
    b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  `len = 0 \/ (w2n x = w2n y /\ w2n x + len <= lo) \/
   (?id b c sz j. FLOOKUP w.rw_sites id = SOME (b,c,sz) /\
                 j+len <= sz /\ w2n x = b+j /\ w2n y = c+j) \/
   (?b c sz j. FLOOKUP w.rw_dyn (b,sz) = SOME c /\
              j+len <= sz /\ w2n x = b+j /\ w2n y = c+j)` suffices_by
    (disch_tac >> rpt gen_tac >> strip_tac >> irule inl_range_demands >>
     conj_tac >- simp[] >> qexists_tac `len` >> simp[]) >>
  irule inl_access_range >> goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`s.rc_fn`, `s.rc_inst`, `io`, `s.rc_state`] >> simp[] >>
  Cases_on `writing` >> fs[ld_joint_geometry_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem aligned_effect_empty_mask_injective[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_memory_demand w.rw_sites w.rw_dyn lo {} a b /\
  inl_memory_demand w.rw_sites w.rw_dyn lo {} a' b' ==>
  (a = a' <=> b = b')
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  irule (Q.INST_TYPE [`:'a` |-> `:num`, `:'b` |-> `:num`] inl_memory_demand_injective) >>
  qexists_tac `w.rw_dyn` >>
  Cases_on `ctx_has_dalloca C`
  >- (qexistsl_tac [`dyn_floor C vs`, `lo`,
        `w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack`, `w.rw_sites`] >>
      simp[] >> fs[inl_dynamic_geometry_def, ld_joint_geometry_def, ld_dyn_floor_ok_def] >>
      metis_tac[]) >>
  qabbrev_tac `floor = MAX lo (dimword (:256))` >>
  qexistsl_tac [`floor`, `lo`, `w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack`, `w.rw_sites`] >>
  `!b z c. FLOOKUP w.rw_dyn (b,z) <> SOME c` by
    (rpt strip_tac >> rename1 `FLOOKUP w.rw_dyn (bd,z) = SOME cd` >>
     fs[dyn_floor_def, inl_dynamic_geometry_def] >>
     `dimword (:256) <= bd /\ bd+z <= w2n s.rc_state.vs_fmp` by metis_tac[] >>
     qspec_then `s.rc_state.vs_fmp` assume_tac w2n_lt >> decide_tac) >>
  simp[ld_dyn_floor_ok_def, ld_joint_geometry_def, Abbr `floor`] >>
  fs[ld_joint_geometry_def] >>
  metis_tac[LESS_IMP_LESS_OR_EQ]
QED

(* Translate the actual source range. Reads use the live-byte mask;
   writes require a pairing even for bytes which are currently tainted. *)
Theorem aligned_effect_access[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
  MEM s.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  inst_wf s.rc_inst /\ eval_operands s.rc_inst.inst_operands s.rc_state = SOME vals /\
  (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
  io.iao_ofst = a /\ io.iao_max_size = SOME n /\
  eval_operand a s.rc_state = SOME x /\ eval_operand n s.rc_state = SOME z /\
  inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y ==>
  if writing then
    !k. k < w2n z ==> inl_memory_demand w.rw_sites w.rw_dyn lo {} (w2n x+k) (w2n y+k)
  else read_memory (w2n x) (w2n z) s.rc_state = read_memory (w2n y) (w2n z) t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `eval_operand io.iao_ofst s.rc_state = SOME x` by simp[] >>
  `MEM (w2n x,w2n z) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                       s.rc_inst s.rc_state)` by
    (drule_all source_memory_access_ranges >> Cases_on `writing` >> fs[]) >>
  `!k mask. k < w2n z /\ w2n x+k NOTIN mask ==>
     inl_memory_demand w.rw_sites w.rw_dyn lo mask (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >> irule aligned_effect_bytes >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  Cases_on `writing` >> simp[] >>
  irule (Q.INST_TYPE [`:'a` |-> `:num # num`] inl_read_memory) >>
  qexistsl_tac [`w.rw_dyn`, `lo`, `s.rc_taint.t_mem`, `w.rw_sites`] >>
  reverse conj_tac
  >- gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_R_def, LET_THM] >>
  fs[] >> qx_gen_tac `k` >> strip_tac >> first_x_assum irule >> simp[] >>
  qpat_x_assum `taint_ok _ _ _ _` (mp_tac o CONJUNCT2 o REWRITE_RULE[taint_ok_def]) >>
  disch_then (qspecl_then [`w2n x`, `w2n z`, `w2n x+k`] mp_tac) >>
  simp[] >> `w2n x + k < w2n x + w2n z` by decide_tac >> fs[]
QED

Theorem aligned_effect_operand_values[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  (!op. MEM op s.rc_inst.inst_operands ==>
    op_taint s.rc_taint op = {} /\
    (!v. op = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v)) /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  MEM t.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp ==>
  !op. MEM op s.rc_inst.inst_operands ==> ?x y.
    eval_operand op s.rc_state = SOME x /\
    eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = SOME y /\
    inl_value_agree w.rw_sites w.rw_dyn
      (op_prov w.rw_occ op) (op_prov s.rc_prov op) {} x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_at (Pat `step_inst _ _ _ _ = _`) ld_external_target_operands_defined >>
  disch_tac >> rpt strip_tac >>
  `MEM (inl_map_operand w.rw_frame.if_var op) t.rc_inst.inst_operands` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `!op. MEM t.rc_inst.inst_opcode _ /\ MEM op t.rc_inst.inst_operands ==> _`
    (qspec_then `inl_map_operand w.rw_frame.if_var op` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!op. MEM op s.rc_inst.inst_operands ==> _`
    (qspec_then `op` (drule_then strip_assume_tac)) >>
  drule_all aligned_effect_address >> metis_tac[]
QED

(* All layouts use the same scalar criterion. In particular a repeated
   operand may serve as both an offset and a scalar syntactically. *)
fun effect_scalar_observation () =
  `!op. MEM op scalars ==>
       eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state` by
    (qx_gen_tac `op` >> strip_tac >>
     `MEM op s.rc_inst.inst_operands /\
      (FILTER ($= op) s.rc_inst.inst_operands = [op] ==>
       !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
            io.iao_ofst <> op)` by
       (qpat_assum `Abbrev (scalars = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
        metis_tac[ld_external_layout_scalars]) >>
     metis_tac[]) >>
  qpat_x_assum `!op. MEM op scalars ==> _` mp_tac >>
  simp[Abbr `scalars`, DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  qpat_x_assum `!op. MEM op s.rc_inst.inst_operands ==> ?x y. _` mp_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  qpat_x_assum `!op. _ /\ (_ ==> _) ==> eval_operand _ _ = _` kall_tac >> gvs[]

fun effect_read_observation () =
  `!p q n. eval_operand off s.rc_state = SOME p /\ eval_operand sz s.rc_state = SOME n /\
     inl_value_agree w.rw_sites w.rw_dyn
       (op_prov w.rw_occ off) (op_prov s.rc_prov off) {} p q ==>
     read_memory (w2n p) (w2n n) s.rc_state = read_memory (w2n q) (w2n n) t.rc_state` by
    (rpt strip_tac >> irule (SIMP_RULE bool_ss [] (Q.INST [`writing` |-> `F`] aligned_effect_access)) >>
     simp[eval_operands_def] >>
     `?io. mem_read_ops s.rc_inst = SOME io /\ io.iao_ofst = off /\ io.iao_max_size = SOME sz` by
       fs[mem_read_ops_def] >>
     metis_tac[])

fun effect_write_observation () =
  `!d e z k. eval_operand ro s.rc_state = SOME d /\ eval_operand rs s.rc_state = SOME z /\
     inl_value_agree w.rw_sites w.rw_dyn
       (op_prov w.rw_occ ro) (op_prov s.rc_prov ro) {} d e /\ k < w2n z ==>
     inl_memory_demand w.rw_sites w.rw_dyn lo {} (w2n d+k) (w2n e+k)` by
    (rpt strip_tac >>
     `?vals. eval_operands s.rc_inst.inst_operands s.rc_state = SOME vals` by
       simp[eval_operands_def] >>
     irule (SIMP_RULE bool_ss [] (Q.INST [`writing` |-> `T`] aligned_effect_access)) >>
     simp[eval_operands_def] >>
     `?io. mem_write_ops s.rc_inst = SOME io /\ io.iao_ofst = ro /\ io.iao_max_size = SOME rs` by
       fs[mem_write_ops_def] >>
     metis_tac[])

fun effect_finish_call () =
  effect_read_observation () >> effect_write_observation () >>
  `!a b a' b'. inl_memory_demand w.rw_sites w.rw_dyn lo {} a b /\
                inl_memory_demand w.rw_sites w.rw_dyn lo {} a' b' ==>
                (a = a' <=> b = b')` by metis_tac[aligned_effect_empty_mask_injective] >>
  simp[inl_reach_effect_inputs_def, eval_operands_def] >> metis_tac[ADD_COMM]

Theorem aligned_effect_decoded[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
  MEM s.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  inst_wf s.rc_inst /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  (!op. MEM op s.rc_inst.inst_operands /\
    (FILTER ($= op) s.rc_inst.inst_operands = [op] ==>
     !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
          io.iao_ofst <> op) ==>
    eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state) /\
  (!op. MEM op s.rc_inst.inst_operands ==> ?x y.
    eval_operand op s.rc_state = SOME x /\
    eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = SOME y /\
    inl_value_agree w.rw_sites w.rw_dyn
      (op_prov w.rw_occ op) (op_prov s.rc_prov op) {} x y) ==>
  inl_reach_effect_inputs lo w.rw_sites w.rw_dyn
    s.rc_inst s.rc_state t.rc_inst t.rc_state (step_inst_base s.rc_inst s.rc_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `s.rc_inst.inst_opcode = CALL`
  >- (`?g addr v off sz ro rs. s.rc_inst.inst_operands = [g;addr;v;off;sz;ro;rs]` by
        fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      qabbrev_tac `scalars = [g;addr;v;sz;rs]` >>
      effect_scalar_observation () >> effect_finish_call ()) >>
  Cases_on `s.rc_inst.inst_opcode = STATICCALL \/ s.rc_inst.inst_opcode = DELEGATECALL`
  >- (qpat_x_assum `_ \/ _` strip_assume_tac >>
      `MEM s.rc_inst.inst_opcode [STATICCALL;DELEGATECALL]` by simp[] >>
      `?g addr off sz ro rs. s.rc_inst.inst_operands = [g;addr;off;sz;ro;rs]` by
        fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      qabbrev_tac `scalars = [g;addr;sz;rs]` >>
      effect_scalar_observation () >> effect_finish_call ()) >>
  Cases_on `s.rc_inst.inst_opcode = CREATE`
  >- (`?v off sz. s.rc_inst.inst_operands = [v;off;sz]` by fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      qabbrev_tac `scalars = [v;sz]` >>
      effect_scalar_observation () >> effect_read_observation () >>
      simp[inl_reach_effect_inputs_def, eval_operands_def]) >>
  `s.rc_inst.inst_opcode = CREATE2` by fs[] >>
  `?v off sz salt. s.rc_inst.inst_operands = [v;off;sz;salt]` by fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qabbrev_tac `scalars = [v;sz;salt]` >>
  effect_scalar_observation () >> effect_read_observation () >>
  simp[inl_reach_effect_inputs_def, eval_operands_def]
QED

Theorem inl_reach_aligned_effect_inputs:
  inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM t.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  (?v. s.rc_inst.inst_outputs = [v]) /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  inl_reach_effect_inputs lo w.rw_sites w.rw_dyn
    s.rc_inst s.rc_state t.rc_inst t.rc_state
    (step_inst_base s.rc_inst s.rc_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all aligned_effect_qualify >> strip_tac >>
  `MEM s.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by fs[] >>
  simp[] >> conj_tac
  >- (qpat_x_assum `MEM s.rc_inst.inst_opcode _` mp_tac >>
      simp[MEM] >> strip_tac >> fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  conj_tac
  >- (drule_all aligned_effect_outputs >> simp[]) >>
  `!op. MEM op s.rc_inst.inst_operands ==>
     op_taint s.rc_taint op = {} /\
     (!v. op = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v)` by
    metis_tac[] >>
  drule_at (Pat `step_inst _ _ _ _ = _`) aligned_effect_operand_values >>
  asm_rewrite_tac[] >> strip_tac >>
  irule aligned_effect_decoded >> metis_tac[]
QED
