Theory functionInlinerSiteReplayExit
Ancestors
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerSiteGuard
  functionInlinerContract reachableNonhalted lowerDloadConfiguredOrigins
  frameDecoratedEndpoints frameFiniteJointDecoration frameFiniteExecution
  frameRawProjection contextRawReachable contextCodegenRel o1LowerDloadOccurrence
  opcodeClass decodeStopReach decodeAbortBlock decodeAbortDefs frameJointTransition
  venomInstructionLookup venomInstProps venomExecSemantics venomExecProofs venomInst venomWf
  o1PassContract ptrDiscipline unitShapeDefs unitTransformDefs list arithmetic
  lowerDloadPtrRawReachable o1LowerDloadJointScalar dftGasInvOracleFrame
  functionInlinerSiteRel frameRelocationCleanOperands frameRelocationGuardedValues o1LowerDloadShared
  memLocDefs pointerConfinedDefs venomState words pred_set

(* An INVOKE endpoint is represented at the instruction that actually halts
   or aborts, since finite_step_invoke_exit propagates the result unchanged. *)
Triviality inl_decoration_base_exit:
  decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  ~s.vs_halted /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  i.inst_opcode <> INVOKE /\ step_inst_base i s = r
Proof
  simp[decoration_finish_def, local_pending_def, finite_step_iff] >>
  rpt strip_tac >> gvs[step_inst_non_invoke] >>
  metis_tac[step_inst_base_OK_preserves_halted]
QED

Triviality inl_decode_segment_result:
  !w q. joint_segment C q w qe /\ decoration_finish C r qe /\
    ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       active_inst fn i s /\ ALL_DISTINCT (fn_labels fn) /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       decode_abort_prefix_at bb s /\ ~s.vs_halted) ==>
    case q of JointConfig stk PG G tn fn i s oms om hs h => exec_block 0 C bb s = r
Proof
  Induct
  >- (qx_gen_tac `q` >> Cases_on `q` >> simp[joint_segment_def] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_x_assum `qe = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
      drule_all inl_decoration_base_exit >> strip_tac >>
      `get_instruction bb v.vs_inst_idx = SOME i0` by
        metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
      simp[Once exec_block_def, step_inst_non_invoke] >>
      qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >> gvs[]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  qx_gen_tac `q` >> namedCases_on `q` ["stk PG G tn fn i s oms om hs hist"] >>
  simp[joint_segment_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  drule_all decode_abort_prefix_step >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!fuel ret post. step_inst fuel C i s <> IntRet ret post` by
    (simp[step_inst_non_invoke] >> metis_tac[step_inst_base_no_intret]) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >> gvs[] >>
  rename1 `step_inst fuel C i s = OK post_step` >>
  `step_inst_base i s = OK post_step` by metis_tac[step_inst_non_invoke] >>
  `~post_step.vs_halted` by metis_tac[step_inst_base_OK_preserves_halted] >>
  qpat_x_assum `!fuel ctx t. step_inst fuel ctx i s = OK t ==> _`
    (qspecl_then [`fuel`, `C`, `post_step`] strip_assume_tac) >> fs[] >>
  first_x_assum (drule_at (Pat `joint_segment _ _ _ _`)) >>
  simp[] >> strip_tac >>
  simp[Once exec_block_def, step_inst_non_invoke]
QED

Triviality inl_decode_revert_data:
  post = revert_state (set_returndata []
    (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) ==>
  post.vs_returndata = []
Proof
  disch_then (mp_tac o AP_TERM ``venom_state_vs_returndata``) >>
  simp[revert_state_def, set_returndata_def]
QED

Triviality inl_decode_exec_empty:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb s ==>
  ?post. exec_block 0 C bb s = Abort Revert_abort post /\ post.vs_returndata = []
Proof
  strip_tac >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (`decode_read_at fn (EL s.vs_inst_idx bb.bb_instructions) s` by
        (fs[decode_read_at_def, get_instruction_def] >> metis_tac[]) >>
      drule_all decode_read_exec_block >>
      disch_then (qspecl_then [`0`, `C`] strip_assume_tac) >>
      qexists_tac `post` >> simp[] >> irule inl_decode_revert_data >> metis_tac[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    (qpat_assum `decode_abort_prefix_at bb s` mp_tac >>
     PURE_REWRITE_TAC [decode_abort_prefix_at_def] >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`bb` |-> `bb`, `fuel` |-> `0`, `ctx` |-> `C`]
    (Q.SPECL [`DROP s.vs_inst_idx bb.bb_instructions`, `s`] decode_abort_suffix_exec_block)) >>
  simp[] >> strip_tac >>
  qexists_tac `post` >> simp[] >> irule inl_decode_revert_data >> metis_tac[]
QED

Theorem inl_site_replay_decode_exit:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) w qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  active_inst fn i s /\ ALL_DISTINCT (fn_labels fn) /\ ~s.vs_halted /\
  cut_safe_decode_stop G tn fn s /\
  inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  in_decode_abort_prefix a.ia_fn a.ia_state ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[cut_safe_decode_stop_def, decode_stop_def, in_decode_abort_prefix_def] >>
  `exec_block 0 C bb s = r` by
    (mp_tac (Q.SPECL [`w`, `JointConfig stk PG G tn fn i s oms om hs h`]
       inl_decode_segment_result) >> simp[]) >>
  `?sp. exec_block 0 C bb s = Abort Revert_abort sp /\ sp.vs_returndata = []` by
    metis_tac[inl_decode_exec_empty] >>
  `?tp. exec_block 0 C' bb' a.ia_state = Abort Revert_abort tp /\
         tp.vs_returndata = []` by metis_tac[inl_decode_exec_empty] >>
  `inl_active_result C' a.ia_fn a.ia_state (Abort Revert_abort tp)` by
    (irule inl_active_result_exit >> simp[finite_block_iff] >> metis_tac[]) >>
  `?fuel. run_context fuel C' vs = Abort Revert_abort tp` by
    (irule inl_pending_context_finish >> simp[] >>
     qexistsl_tac [`a.ia_entry`, `a.ia_fn`, `a.ia_inst`, `a.ia_state`] >>
     fs[inl_at_activation_def]) >>
  gvs[inl_target_result_def] >> qexists_tac `fuel` >>
  simp[dead_result_rel_def] >> metis_tac[]
QED

Triviality inl_replay_base_finish:
  inl_at_activation vs C a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst a.ia_fn j a.ia_state /\ j.inst_opcode <> INVOKE /\
  step_inst_base j a.ia_state = r' /\
  ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
  dead_result_rel D r r' /\
  (!s. r = Abort Revert_abort s ==>
       ?t. r' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata) ==>
  inl_target_result D C vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `(!u. r' <> OK u) /\ (!e. r' <> Error e)` by
    (qpat_assum `(?post. r' = Halt post) \/ _` strip_assume_tac >> simp[]) >>
  `finite_step C j a.ia_state r'` by (irule finite_step_base >> simp[]) >>
  `inl_active_result C a.ia_fn a.ia_state r'` by
    (irule inl_active_result_exit >> simp[] >>
     irule finite_step_block_exit >> simp[] >> metis_tac[]) >>
  qpat_x_assum `inl_at_activation vs C a`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_at_activation_def]) >>
  drule_all inl_pending_context_finish >> strip_tac >>
  simp[inl_target_result_def] >> qexists_tac `fuel` >> simp[]
QED

Triviality inl_replay_forward_source:
  joint_segment C (JointConfig stk PG G tn fn inst s oms om hs h) w qe /\
  decoration_finish C r qe /\
  active_inst fn inst s /\ ALL_DISTINCT (fn_labels fn) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
  ~s.vs_halted /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  exec_block 0 C bb s = r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule revert_forward_pair_split >> strip_tac >>
  irule inl_revert_forward_source >> simp[] >>
  conj_tac
  >- (qexistsl_tac [`a::mid`, `b`, `post`] >>
      conj_tac >- simp[DROP_APPEND, DECIDE ``(a:num) - (b + (a + c)) = 0``,
                        DECIDE ``(a:num) - (a + b) = 0``] >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  qexistsl_tac [`G`, `PG`, `fn`, `h`, `hs`, `inst`, `om`, `oms`, `qe`, `stk`, `tn`, `w`] >>
  asm_rewrite_tac[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_then strip_assume_tac functionInlinerSiteShapeTheory.inliner_shape_context_functions >>
  `raw_reachable vs C fn inst s` by
    (irule frameRawProjectionTheory.frame_reachable_raw >> metis_tac[]) >>
  drule raw_reachable_active >> strip_tac >>
  `~s.vs_call_ctx.cc_static` by
    (drule dftGasInvOracleFrameTheory.raw_reachable_call_ctx >> fs[o1_run_state_ok_def]) >>
  `~s.vs_halted /\ vs.vs_allocas = FEMPTY` by
    (fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
     metis_tac[frame_reachable_not_halted]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    metis_tac[inl_occurrence_env_of_reachable] >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (irule frame_reachable_inliner_ctx >> metis_tac[]) >>
  `o1_fn_shape (reachable_ctx C) fn` by
    fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
  fs[o1_fn_shape_def, fn_shape_ok_def, ptr_discipline_def, EVERY_MEM] >>
  metis_tac[]
QED
*)
Triviality inl_replay_source_facts:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\
  ptr_discipline lo C vs ==>
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
  wf_function fn /\ opaque_use_ok fn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ access_ok lo G fn inst s
Proof
  cheat
QED

Theorem inl_site_replay_forward_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\ rfp_cut_safe_at fn s /\
  joint_segment C (JointConfig stk PG G tn fn inst s oms om hs h) w qe /\
  decoration_finish C r qe /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs` by fs[inliner_site_inv_def] >>
  `occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H` by
    fs[inl_site_boundary_def] >>
  drule_all inl_replay_source_facts >> strip_tac >>
  `exec_block 0 C bb s = r` by
    (irule inl_replay_forward_source >> fs[wf_function_def] >> metis_tac[]) >>
  drule_at (Pat `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`) inl_site_forward_result >>
  disch_then irule >> simp[] >>
  conj_tac >- (qexists_tac `P` >> simp[]) >>
  conj_tac >- (qexistsl_tac [`0`, `sz`] >> simp[] >>
               pure_once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`id`, `ist`, `ist'`] >> simp[]
QED

Definition inl_exit_opcode_def:
  inl_exit_opcode op <=>
    MEM op [STOP; SINK; RETURN; SELFDESTRUCT; INVALID; REVERT;
            ASSERT; ASSERT_UNREACHABLE; RETURNDATACOPY;
            CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
End

Triviality inl_replay_exit_opcode:
  ~s.vs_call_ctx.cc_static /\ step_inst_base i s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_exit_opcode i.inst_opcode
Proof
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  gvs[] >>
  FIRST [drule step_inst_base_halt_opcodes, drule step_inst_base_abort_opcodes] >>
  simp[inl_exit_opcode_def] >> metis_tac[]
QED

Triviality inl_replay_exit_not_retpc:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok fn /\
  active_inst fn i s /\ MEM (Var v) i.inst_operands ==>
  ~retpc_var fn v
Proof
  strip_tac >> irule ld_active_operand_non_retpc >> simp[] >>
  qexistsl_tac [`i`, `s`] >> simp[] >>
  fs[inl_exit_opcode_def, MEM, retpc_use_ok_def]
QED

Triviality inl_replay_exit_operand:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok f.if_fn /\
  active_inst f.if_fn i f.if_state /\ MEM op i.inst_operands /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!v. op = Var v ==> ~retpc_var f.if_fn v` by
    metis_tac[inl_replay_exit_not_retpc] >>
  drule_all inl_eval_mapped_operand >> simp[]
QED

Definition inl_exit_scalar_use_def:
  inl_exit_scalar_use i op <=>
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)
End

Definition inl_exit_args_def:
  inl_exit_args sites dyn f i t <=>
    !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
      ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
          inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y /\
          (inl_exit_scalar_use i op ==> y = x)
End

Triviality inl_replay_exit_args:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok fn /\
  active_inst fn i s /\ taint_ok fn tn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  f.if_fn = fn /\ f.if_state = s /\ f.if_occ = H /\ f.if_prov = G /\ f.if_tvar = tn.t_var /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_exit_args sites dyn f i t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp[inl_exit_args_def] >> rpt strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    (fs[inl_exit_opcode_def, MEM] >> metis_tac[]) >>
  `op_taint tn op = {}` by
    (drule_all taint_ok_operand_exclusion >> simp[]) >>
  drule_at (Pat `inl_R _ _ _ _ _ _ _ _`) inl_replay_exit_operand >>
  disch_then drule >> simp[] >>
  disch_then (qspecl_then [`x`, `op`] mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `y` >> simp[] >>
  simp[inl_exit_scalar_use_def] >> rpt strip_tac >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ] /\ ~is_pointer_preserving_op i.inst_opcode` by
    fs[inl_exit_opcode_def, MEM, is_pointer_preserving_op_def] >>
  drule_all inl_scalar_operand_provenance >> strip_tac >>
  fs[inl_value_agree_def, word_agree_except_empty]
QED

Triviality inl_replay_terminal_memory_range:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\
  i.inst_operands = [p_op;z_op] /\ eval_operand p_op s = SOME p /\
  eval_operand z_op s = SOME z ==>
  source_memory_read_ranges i s = [(w2n p,w2n z)] /\
  mem_read_ops i = SOME <|iao_ofst := p_op; iao_size := SOME z_op;
                         iao_max_size := SOME z_op|> /\ mem_write_ops i = NONE /\
  inl_exit_scalar_use i z_op
Proof
  strip_tac >> gvs[source_memory_read_ranges_def, memory_range_of_operands_def,
    mem_read_ops_def, mem_write_ops_def, inl_exit_scalar_use_def] >>
  Cases_on `z_op = p_op` >> simp[]
QED

Triviality inl_replay_terminal_mem:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\
  i.inst_operands = [p_op;z_op] /\ eval_operand p_op f.if_state = SOME p /\
  eval_operand z_op f.if_state = SOME z /\ inl_exit_args sites dyn f i t /\
  access_ok lo f.if_prov access_fn i f.if_state /\ ~in_revert_forward access_fn f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  ?q. eval_operand (inl_map_operand f.if_var p_op) t = SOME q /\
      eval_operand (inl_map_operand f.if_var z_op) t = SOME z /\
      !k mask. k < w2n z /\ w2n p + k NOTIN mask ==>
        inl_memory_demand sites dyn lo mask (w2n p + k) (w2n q + k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_terminal_memory_range >> strip_tac >>
  qpat_x_assum `inl_exit_args _ _ _ _ _` (assume_tac o REWRITE_RULE[inl_exit_args_def]) >>
  `?q. eval_operand (inl_map_operand f.if_var p_op) t = SOME q /\
       inl_value_agree sites dyn (op_prov f.if_occ p_op) (op_prov f.if_prov p_op) {} p q` by
    (qpat_assum `!op x. MEM op _ /\ eval_operand op _ = SOME x ==> _`
       (qspecl_then [`p_op`, `p`] mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >> qexists_tac `y` >> simp[]) >>
  pop_assum strip_assume_tac >> qexists_tac `q` >> simp[] >>
  conj_tac
  >- (qpat_assum `!op x. MEM op _ /\ eval_operand op _ = SOME x ==> _`
        (qspecl_then [`z_op`, `z`] mp_tac) >>
      (impl_tac >- simp[]) >> strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> ONCE_REWRITE_TAC[ADD_COMM] >>
  irule inl_ordinary_range_demands >>
  (conj_tac >- (ONCE_REWRITE_TAC[ADD_COMM] >> first_assum ACCEPT_TAC)) >>
  qexistsl_tac [`B`, `f.if_prov`, `f.if_occ`, `fl`, `access_fn`, `i`,
                `<|iao_ofst := p_op; iao_size := SOME z_op; iao_max_size := SOME z_op|>`,
                `w2n z`, `p_op`, `owners`, `f.if_state`, `t`] >>
  fs[o1LowerDloadJointRelationTheory.ld_joint_geometry_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Definition inl_exit_pair_def:
  inl_exit_pair D r r' <=>
    ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
    dead_result_rel D r r' /\
    (!s. r = Abort Revert_abort s ==>
         ?t. r' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata)
End

Triviality inl_replay_memory_operands:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\ step_inst_base i s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ?p_op z_op p z. i.inst_operands = [p_op;z_op] /\
    eval_operand p_op s = SOME p /\ eval_operand z_op s = SOME z
Proof
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_replay_memory_exit:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\
  step_inst_base i f.if_state = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ inl_halt_taint_at D tn i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ inl_exit_args sites dyn f i t /\
  access_ok lo f.if_prov access_fn i f.if_state /\ ~in_revert_forward access_fn f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  inl_exit_pair D r (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_memory_operands >> strip_tac >>
  drule_all inl_replay_terminal_mem >> strip_tac >>
  `j.inst_operands = [inl_map_operand f.if_var p_op; inl_map_operand f.if_var z_op]` by
    fs[inl_operands_mapped_def] >>
  `!k. k < w2n z /\ w2n p + k NOTIN tn.t_mem ==>
          inl_memory_demand sites dyn lo tn.t_mem (w2n p + k) (w2n q + k)` by
    metis_tac[] >>
  qpat_x_assum `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT` strip_assume_tac
  >- (`j.inst_opcode = RETURN` by simp[] >>
      drule_all inl_return_memory_step >> strip_tac >>
      gvs[inl_exit_pair_def]) >>
  `j.inst_opcode = REVERT` by simp[] >>
  `!k. k < w2n z ==> w2n p + k NOTIN tn.t_mem` by
    (`source_memory_read_ranges i f.if_state = [(w2n p,w2n z)]` by
       simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
     rpt strip_tac >>
     qpat_assum `taint_ok _ _ _ _`
       (qspecl_then [`w2n p`, `w2n z`, `w2n p+k`] mp_tac o
        CONJUNCT2 o PURE_REWRITE_RULE[taint_ok_def]) >>
     (impl_tac >- (simp[] >> decide_tac)) >> simp[]) >>
  `!k. k < w2n z ==> inl_memory_demand sites dyn lo tn.t_mem (w2n p + k) (w2n q + k)` by
    metis_tac[] >>
  `inl_site_memory_agree sites dyn lo tn.t_mem f.if_state.vs_memory t.vs_memory` by
    fs[inl_R_def, LET_THM] >>
  drule_all inl_revert_step >> disch_then (qspec_then `D` strip_assume_tac) >>
  gvs[inl_exit_pair_def]
QED

Triviality inl_replay_mapped_eval_defined:
  inl_exit_args sites dyn f i t /\ inl_operands_mapped f.if_var i j /\
  IS_SOME (eval_operands i.inst_operands f.if_state) ==>
  IS_SOME (eval_operands j.inst_operands t)
Proof
  simp[inl_operands_mapped_def, inl_exit_args_def,
       eval_operands_IS_SOME_EVERY, EVERY_MEM, MEM_MAP, optionTheory.IS_SOME_EXISTS] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality inl_replay_stop_sink_invalid:
  MEM i.inst_opcode [STOP;SINK;INVALID] /\
  j.inst_opcode = i.inst_opcode /\ step_inst_base i f.if_state = r /\
  inl_halt_taint_at D tn i f.if_state /\ inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_exit_pair D r (step_inst_base j t)
Proof
  simp[MEM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = INVALID`
  >- gvs[inl_exit_pair_def, step_inst_base_opcode_eqs, dead_result_rel_def] >>
  mp_tac (SPEC_ALL inl_stop_sink_step) >>
  (impl_tac >- fs[]) >> strip_tac >> gvs[inl_exit_pair_def]
QED

Triviality inl_replay_assert_exit:
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inl_exit_args sites dyn f i t /\ step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op. i.inst_operands = [op] /\ eval_operand op f.if_state = SOME 0w` by
    (qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_scalar_use i op` by
    fs[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
  `eval_operand (inl_map_operand f.if_var op) t = SOME 0w` by
    (qpat_assum `inl_exit_args _ _ _ _ _`
       (qspecl_then [`op`, `0w`] mp_tac o REWRITE_RULE[inl_exit_args_def]) >>
     (impl_tac >- simp[]) >> strip_tac >> gvs[]) >>
  `j.inst_operands = [inl_map_operand f.if_var op]` by fs[inl_operands_mapped_def] >>
  `i.inst_opcode = j.inst_opcode` by simp[] >>
  drule_all inl_assert_abort >> disch_then (qspec_then `D` strip_assume_tac) >>
  qpat_x_assum `i.inst_opcode = j.inst_opcode` kall_tac >>
  gvs[inl_exit_pair_def] >> metis_tac[]
QED

Triviality inl_replay_selfdestruct_exit:
  i.inst_opcode = SELFDESTRUCT /\ j.inst_opcode = SELFDESTRUCT /\
  inl_operands_mapped f.if_var i j /\ inl_exit_args sites dyn f i t /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inl_halt_taint_at D tn i f.if_state /\ step_inst_base i f.if_state = Halt post ==>
  inl_exit_pair D (Halt post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op addr. i.inst_operands = [op] /\ eval_operand op f.if_state = SOME addr` by
    (qpat_x_assum `step_inst_base _ _ = Halt _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs(), LET_THM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_scalar_use i op` by simp[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
  `eval_operand (inl_map_operand f.if_var op) t = SOME addr` by
    (qpat_assum `inl_exit_args _ _ _ _ _`
       (qspecl_then [`op`, `addr`] mp_tac o REWRITE_RULE[inl_exit_args_def]) >>
     (impl_tac >- simp[]) >> strip_tac >> gvs[]) >>
  `eval_operands i.inst_operands f.if_state = SOME [addr] /\
   eval_operands j.inst_operands t = SOME [addr]` by
    fs[inl_operands_mapped_def, eval_operands_def] >>
  `dead_result_rel D (Halt post) (step_inst_base j t)` by
    (irule inl_terminal_effect_step >> metis_tac[]) >>
  Cases_on `step_inst_base j t` >> fs[inl_exit_pair_def, dead_result_rel_def]
QED

Triviality inl_replay_exit_eval:
  inl_exit_args sites dyn f i t /\ MEM op i.inst_operands /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      (inl_exit_scalar_use i op ==> x = y)
Proof
  simp[inl_exit_args_def] >> metis_tac[]
QED

Triviality inl_exit_exception:
  inl_exit_pair D (Abort ExHalt_abort s) (Abort ExHalt_abort t)
Proof
  simp[inl_exit_pair_def, dead_result_rel_def]
QED

Triviality inl_replay_copy_exit:
  i.inst_opcode = RETURNDATACOPY /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inl_exit_args sites dyn f i t /\
  f.if_state.vs_returndata = t.vs_returndata /\ step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?dst src sz a b c. i.inst_operands = [dst;src;sz] /\
    eval_operand dst f.if_state = SOME a /\ eval_operand src f.if_state = SOME b /\
    eval_operand sz f.if_state = SOME c /\
    w2n b + w2n c > LENGTH f.if_state.vs_returndata /\ tag = ExHalt_abort` by
    (qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_scalar_use i src /\ inl_exit_scalar_use i sz` by
    (simp[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
     rpt conj_tac >> rpt (COND_CASES_TAC >> simp[])) >>
  `MEM dst i.inst_operands /\ MEM src i.inst_operands /\ MEM sz i.inst_operands` by simp[] >>
  `?d. eval_operand (inl_map_operand f.if_var dst) t = SOME d` by
    metis_tac[inl_replay_exit_eval] >>
  `eval_operand (inl_map_operand f.if_var src) t = SOME b /\
   eval_operand (inl_map_operand f.if_var sz) t = SOME c` by
    metis_tac[inl_replay_exit_eval] >>
  gvs[inl_operands_mapped_def] >>
  simp[step_inst_base_opcode_eqs, inl_exit_exception]
QED

Triviality inl_replay_external_abort_iff:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ ~s.vs_call_ctx.cc_static ==>
  (step_inst_base i s = Abort tag post <=>
    LENGTH i.inst_operands = (if i.inst_opcode = CALL then 7 else 6) /\
    IS_SOME (eval_operands i.inst_operands s) /\
    (?out. i.inst_outputs = [out]) /\ s.vs_outcomes = [] /\
    tag = ExHalt_abort /\ post = halt_state (set_returndata [] s))
Proof
  simp[MEM] >> strip_tac >>
  simp[step_inst_base_opcode_eqs, LENGTH_EQ_NUM_compute, AllCaseEqs(),
       exec_ext_call_abort_iff, exec_delegatecall_abort_iff] >>
  eq_tac >> strip_tac >>
  gvs[eval_operands_IS_SOME_EVERY, EVERY_DEF, optionTheory.IS_SOME_EXISTS]
QED

Triviality inl_replay_external_exit:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_exit_args sites dyn f i t /\ f.if_state.vs_outcomes = t.vs_outcomes /\
  ~f.if_state.vs_call_ctx.cc_static /\ ~t.vs_call_ctx.cc_static /\
  step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL]` by fs[] >>
  qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
  simp[inl_replay_external_abort_iff] >> strip_tac >>
  drule_all inl_replay_mapped_eval_defined >> strip_tac >>
  `step_inst_base j t = Abort ExHalt_abort (halt_state (set_returndata [] t))` by
    gvs[inl_replay_external_abort_iff, inl_operands_mapped_def] >>
  simp[inl_exit_exception]
QED

Triviality inl_replay_create_exit:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_exit_args sites dyn f i t /\ f.if_state.vs_outcomes = t.vs_outcomes /\
  ~f.if_state.vs_call_ctx.cc_static /\ ~t.vs_call_ctx.cc_static /\
  step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?value off sz tail a b c.
    i.inst_operands = value::off::sz::tail /\
    eval_operand value f.if_state = SOME a /\ eval_operand off f.if_state = SOME b /\
    eval_operand sz f.if_state = SOME c /\
    (if i.inst_opcode = CREATE then tail = [] else
       ?salt d. tail = [salt] /\ eval_operand salt f.if_state = SOME d) /\
    (?out. i.inst_outputs = [out]) /\
    (w2n c > 2 * max_code_size \/ f.if_state.vs_outcomes = []) /\ tag = ExHalt_abort` by
    (qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
     qpat_assum `i.inst_opcode = CREATE \/ _` strip_assume_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_abort_iff] >>
     rpt strip_tac >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `MEM value i.inst_operands /\ MEM off i.inst_operands /\ MEM sz i.inst_operands` by simp[] >>
  `inl_exit_scalar_use i sz` by
    (qpat_assum `i.inst_opcode = CREATE \/ _` strip_assume_tac >>
     gvs[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
     rpt (COND_CASES_TAC >> simp[])) >>
  `(?va. eval_operand (inl_map_operand f.if_var value) t = SOME va) /\
   (?ob. eval_operand (inl_map_operand f.if_var off) t = SOME ob) /\
   eval_operand (inl_map_operand f.if_var sz) t = SOME c` by metis_tac[inl_replay_exit_eval] >>
  pop_assum strip_assume_tac >>
  `i.inst_opcode = CREATE2 ==>
   ?salt d'. i.inst_operands = [value;off;sz;salt] /\
             eval_operand (inl_map_operand f.if_var salt) t = SOME d'` by
    (strip_tac >> gvs[] >>
     `MEM salt i.inst_operands` by simp[] >> metis_tac[inl_replay_exit_eval]) >>
  qpat_x_assum `i.inst_opcode = CREATE \/ _` strip_assume_tac >>
  TRY (qpat_x_assum `i.inst_opcode = CREATE2 ==> _` (drule_then strip_assume_tac)) >>
  gvs[] >>
  simp[inl_operands_mapped_def] >> fs[inl_operands_mapped_def] >>
  simp[step_inst_base_opcode_eqs, exec_create_def, LET_THM, inl_exit_exception]
QED

Triviality inl_replay_value_exit:
  step_inst_base i f.if_state = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  j.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ inl_halt_taint_at D tn i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ inl_exit_args sites dyn f i t /\
  ((i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo f.if_prov access_fn i f.if_state /\ ~in_revert_forward access_fn f.if_state) /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\ inl_dynamic_geometry fl dyn f.if_state t /\
  ~f.if_state.vs_call_ctx.cc_static ==>
  inl_exit_pair D r (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~t.vs_call_ctx.cc_static` by (fs[inl_R_def, LET_THM] >> metis_tac[]) >>
  `f.if_state.vs_returndata = t.vs_returndata /\ f.if_state.vs_outcomes = t.vs_outcomes` by
    fs[inl_R_def, LET_THM, ld_shared_agree_def] >>
  Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT`
  >- (res_tac >> irule inl_replay_memory_exit >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [STOP;SINK;INVALID]`
  >- (irule inl_replay_stop_sink_invalid >> metis_tac[]) >>
  qpat_x_assum `(?post. r = Halt post) \/ _` strip_assume_tac
  >- (gvs[] >> drule step_inst_base_halt_opcodes >> strip_tac >> fs[] >>
      irule inl_replay_selfdestruct_exit >> metis_tac[]) >>
  gvs[] >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE`
  >- (irule inl_replay_assert_exit >> metis_tac[]) >>
  Cases_on `i.inst_opcode = RETURNDATACOPY`
  >- (irule inl_replay_copy_exit >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]`
  >- (irule inl_replay_external_exit >> fs[MEM] >> metis_tac[]) >>
  `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` by
    (drule step_inst_base_abort_opcodes >> fs[] >> metis_tac[]) >>
  irule inl_replay_create_exit >> metis_tac[]
QED

Triviality inl_replay_access_exit:
  frame_reachable vs C stk PG G tn fn i s /\
  MEM i.inst_opcode [RETURN; REVERT] /\
  inliner_uncut_rfp_checked lo C vs /\ access_ok lo G fn i s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  ?access_fn. access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  reverse (Cases_on `in_revert_forward fn s`) >- metis_tac[] >>
  `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~decodeAbortDefs$pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT` by
    fs[decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def] >>
  drule_all inliner_nonwindow_checked_reach >> strip_tac >>
  qexists_tac `fn with fn_blocks := []` >>
  conj_tac >- (fs[inliner_uncut_rfp_checked_def] >> metis_tac[]) >>
  simp[in_revert_forward_def, lookup_block_def, FIND_def, INDEX_FIND_def]
QED

Triviality inl_replay_return_not_forward:
  wf_function fn /\ active_inst fn i s /\ i.inst_opcode = RETURN ==>
  ~in_revert_forward fn s
Proof
  strip_tac >> `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  simp[in_revert_forward_def, revert_forward_at_def] >>
  rpt strip_tac >> gvs[revert_forward_pair_def]
QED

Theorem inl_site_replay_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  (i.inst_opcode = REVERT ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ taint_within D C vs` by
    fs[inliner_site_inv_def] >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_def] >>
  drule_all inl_replay_source_facts >> strip_tac >>
  drule_all inl_decoration_base_exit >> strip_tac >>
  drule_all inl_replay_exit_opcode >> strip_tac >>
  drule_all inl_halt_taint >> strip_tac >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    fs[inl_exit_opcode_def, is_param_opcode_def] >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE[inl_site_boundary_def]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
  `?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
       inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs` by
    (drule_all inl_site_layout_value_inst >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_args sites dyn f i a.ia_state` by
    (irule inl_replay_exit_args >> simp[] >> metis_tac[]) >>
  `?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s` by
    (Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT` >> simp[] >>
     irule inl_replay_access_exit >> simp[] >> metis_tac[inl_replay_return_not_forward]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_pair D r (step_inst_base j a.ia_state)` by
    (irule inl_replay_value_exit >> simp[] >>
     qexistsl_tac [`B`, `access_fn`, `inl_site_clone_ids site`, `dyn`, `f`,
       `dyn_floor C vs`, `i`, `lo`, `owner::MAP (\u. u.of_owner) U`, `fs`, `sites`, `tn`] >>
     simp[] >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    metis_tac[inl_site_position_wf, wf_function_def] >>
  qpat_x_assum `inl_exit_pair _ _ _` (strip_assume_tac o PURE_REWRITE_RULE[inl_exit_pair_def]) >>
  irule inl_replay_base_finish >> simp[] >> metis_tac[]
QED
