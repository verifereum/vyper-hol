Theory functionInlinerSiteRun
Ancestors
  functionInlinerSiteRel functionInlinerSiteStep o1LowerDloadRangeTransport
  o1LowerDloadRelocationKernel o1PassContract functionInlinerSiteInv
  o1ContractSimplifyCfgSrcFrame lowerDloadConfiguredOrigins contextCodegenRel
  functionInlinerPhiTransport functionInlinerSiteLayout
  ptrDiscipline list rich_list venomExecSemantics venomExecProofs venomState
  venomInst words frameRelocationDemand frameFiniteExecution returndataForwardReadback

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
